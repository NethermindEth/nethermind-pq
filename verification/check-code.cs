#:property PublishAot=false

// Checks that the proofs in the repository are about the code that build.sh has just built, without running Lean:
// the Nethermind.PQ.dll whose SHA-256 the gates pin, and the compiled methods recorded in proved-code.txt.
// Metadata tokens are written as the members they name, so code elsewhere in the assembly does not change the record.

using System.Reflection;
using System.Reflection.Emit;
using System.Runtime.Loader;
using System.Security.Cryptography;
using System.Text;
using System.Text.Json;

const string output = "artifacts/build/bin/Nethermind.PQ.Ethereum/release_net11.0/";
const string core = "Nethermind.PQ.Ethereum.LeanSphincs.LeanSphincsN20Core";
const string update = "If the change is intended, follow \"Updating the pins\" in verification/README.md.";

var hash = Sha256(File.ReadAllBytes(output + "Nethermind.PQ.dll"));
using var gates = JsonDocument.Parse(File.ReadAllBytes("gates.json"));
foreach (var gate in gates.RootElement.GetProperty("gates").EnumerateArray())
{
    if (gate.TryGetProperty("importSha256", out var pins) && pins.GetProperty("Nethermind.PQ").GetString() != hash)
        throw new InvalidDataException(
            $"{gate.GetProperty("name")} is proved against another Nethermind.PQ.dll than this one, {hash}. {update}");
}

var opcodes = typeof(OpCodes).GetFields().Select(field => (OpCode)field.GetValue(null)!).ToDictionary(code => code.Value);
var context = new AssemblyLoadContext("proved");
context.LoadFromAssemblyPath(Path.GetFullPath(output + "Nethermind.PQ.dll"));
var type = context.LoadFromAssemblyPath(Path.GetFullPath(output + "Nethermind.PQ.Ethereum.dll")).GetType(core, true)!;
const BindingFlags all = BindingFlags.Static | BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.DeclaredOnly;
var lines = type.GetMethods(all).Select(method => $"{method} {Sha256(Encoding.UTF8.GetBytes(Describe(method)))}");
var actual = string.Join('\n', lines.Order(StringComparer.Ordinal)) + "\n";
File.WriteAllText("artifacts/proved-code.txt", actual);
if (actual != File.ReadAllText("proved-code.txt").ReplaceLineEndings("\n"))
    throw new InvalidDataException($"{core} compiles to other code than proved-code.txt records. {update}");
Console.WriteLine($"The proofs are about this build: Nethermind.PQ.dll {hash} and the code of {core}.");

string Describe(MethodInfo method)
{
    var body = method.GetMethodBody()!;
    var il = body.GetILAsByteArray()!;
    var text = new StringBuilder($"{method.Attributes} {method.MethodImplementationFlags} {body.InitLocals} {body.MaxStackSize}\n");
    foreach (var local in body.LocalVariables) text.Append(local).Append('\n');
    foreach (var clause in body.ExceptionHandlingClauses) text.Append(clause).Append('\n');
    for (var at = 0; at < il.Length;)
    {
        var code = opcodes[il[at] == 0xFE ? (short)(0xFE00 | il[at + 1]) : il[at]];
        at += code.Size;
        var size = code.OperandType switch
        {
            OperandType.InlineNone => 0,
            OperandType.ShortInlineBrTarget or OperandType.ShortInlineI or OperandType.ShortInlineVar => 1,
            OperandType.InlineVar => 2,
            OperandType.InlineI8 or OperandType.InlineR => 8,
            OperandType.InlineSwitch => 4 + 4 * BitConverter.ToInt32(il, at),
            _ => 4,
        };
        text.Append(code).Append(' ').Append(code.OperandType switch
        {
            OperandType.InlineMethod or OperandType.InlineField or OperandType.InlineType or OperandType.InlineTok =>
                Name(method.Module.ResolveMember(BitConverter.ToInt32(il, at))!),
            OperandType.InlineString => method.Module.ResolveString(BitConverter.ToInt32(il, at)),
            OperandType.InlineSig => throw new NotSupportedException($"{method} has a call through a pointer."),
            _ => Convert.ToHexString(il, at, size),
        }).Append('\n');
        at += size;
    }
    return text.ToString();
}

static string Name(MemberInfo member) => member is Type type
    ? type.AssemblyQualifiedName ?? type.ToString()
    : $"{Name(member.DeclaringType!)}::{member}";

static string Sha256(byte[] bytes) => Convert.ToHexStringLower(SHA256.HashData(bytes));
