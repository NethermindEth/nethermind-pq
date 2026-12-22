#:property PublishAot=false

using System.Security.Cryptography;
using System.Text;
using System.Text.Json;

using var manifest = JsonDocument.Parse(File.ReadAllBytes("gates.json"));
using var results = JsonDocument.Parse(File.ReadAllBytes("artifacts/results.json"));
var rows = results.RootElement.GetProperty("rows").EnumerateArray().ToDictionary(row => Field(row, "gate"));
var assembly = Field(manifest.RootElement.GetProperty("defaults"), "assembly");
var hash = Sha256(File.ReadAllBytes(assembly));
var statements = new StringBuilder();

// The term records imported definitions by name. LeanCIL hashes the checkout's original line endings.
var sources = new Dictionary<string, string[]>();
foreach (var file in new[] { "Contracts.lean", "Hashing.lean", "Model.lean" })
{
    var source = $"Nethermind/PQ/Ethereum/LeanSphincs/{file}";
    var bytes = File.ReadAllBytes(source);
    var text = Encoding.UTF8.GetString(bytes).Replace("\r\n", "\n");
    var lf = Sha256(Encoding.UTF8.GetBytes(text));
    var crlf = Sha256(Encoding.UTF8.GetBytes(text.Replace("\n", "\r\n")));
    sources.Add(source, [lf, crlf, Sha256(bytes)]);
    statements.AppendLine($"{source} SHA-256 {lf}");
}
statements.AppendLine();

foreach (var gate in manifest.RootElement.GetProperty("gates").EnumerateArray())
{
    var name = Field(gate, "name");
    if (!rows.Remove(name, out var row) || Field(row, "profile") != "scalar" || Field(row, "variant") != "production")
        throw new InvalidDataException($"Missing or unexpected scalar production result for {name}.");

    var path = Path.Combine(Field(row, "output"), "verified.json");
    using var record = JsonDocument.Parse(File.ReadAllBytes(path));
    var proof = record.RootElement;
    var theorem = Field(gate, "theorem");
    if (Field(row, "theorem") != theorem || Field(proof, "theorem") != theorem || Field(proof, "assemblySha256") != hash)
        throw new InvalidDataException($"Theorem or assembly mismatch for {name}.");

    var inputs = proof.GetProperty("inputs");
    foreach (var (source, digests) in sources)
    {
        var matches = inputs.EnumerateObject()
            .Where(input => input.Name.StartsWith("consumer:", StringComparison.Ordinal) &&
                input.Name.Replace('\\', '/').EndsWith("/" + source, StringComparison.Ordinal))
            .Select(input => input.Value.GetString()).ToArray();
        if (matches is not [var digest] || !digests.Contains(digest))
            throw new InvalidDataException($"Missing or mismatched {source} input for {name}. See {path}.");
    }

    var assumed = proof.TryGetProperty("assumedContracts", out var contracts) && contracts.GetArrayLength() > 0;
    var status = assumed ? "verified-assuming" : "verified";
    if (Field(row, "expect") != "verified" || Field(row, "status") != status)
        throw new InvalidDataException($"Expected {status} for {name}.");

    var identity = proof.GetProperty("statementIdentity");
    if (!identity.TryGetProperty("term", out var term) || term.ValueKind != JsonValueKind.Object)
        throw new InvalidDataException($"Missing statement term for {name}. See {path}.");

    var termHash = Sha256(JsonSerializer.SerializeToUtf8Bytes(term));
    statements.AppendLine($"{name} [{status}] {Field(gate, "method")}");
    statements.AppendLine($"  term SHA-256 {termHash}");
    if (assumed)
    {
        foreach (var contract in contracts.EnumerateArray())
            statements.AppendLine($"  assuming {Field(contract, "identity")}");
    }
    statements.AppendLine(Field(proof, "theoremAudit").TrimEnd()).AppendLine();
}

if (rows.Count != 0)
    throw new InvalidDataException($"Unexpected gate results for {string.Join(", ", rows.Keys)}.");

var actual = statements.ToString().TrimEnd().ReplaceLineEndings("\n") + "\n";
File.WriteAllText("artifacts/gate-statements.txt", actual);
if (actual != File.ReadAllText("expected-gates.txt").ReplaceLineEndings("\n"))
    throw new InvalidDataException("Gate sources, names, assumptions or statements changed. Review the diff between expected-gates.txt and artifacts/gate-statements.txt.");

Console.WriteLine($"Verified gate statements for {assembly} (SHA-256 {hash}).");

static string Sha256(byte[] bytes) => Convert.ToHexStringLower(SHA256.HashData(bytes));

static string Field(JsonElement value, string name) =>
    value.GetProperty(name).GetString() ?? throw new InvalidDataException($"Missing {name}.");
