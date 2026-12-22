#:property PublishAot=false

using System.IO.Compression;
using System.Reflection;
using System.Runtime.Loader;
using System.Security.Cryptography;

const string core = "Nethermind.PQ";
const string ethereum = core + ".Ethereum";
const string verifier = ethereum + ".LeanSphincs.LeanSphincsN20";

var packages = Directory.GetFiles("artifacts/packages", "*.nupkg");
var reference = LoadBuild("gate", name => File.ReadAllBytes($"artifacts/build/bin/{name}/release_net11.0/{name}.dll"));
foreach (var framework in new[] { "net10.0", "net11.0" })
{
    var packed = LoadBuild(framework, name =>
    {
        var path = $"lib/{framework}/{name}.dll";
        var files = new List<byte[]>();
        foreach (var package in packages)
        {
            using var archive = ZipFile.OpenRead(package);
            if (archive.GetEntry(path) is not { } entry) continue;
            using var stream = entry.Open();
            using var bytes = new MemoryStream();
            stream.CopyTo(bytes);
            files.Add(bytes.ToArray());
        }
        if (files.Count != 1) throw new InvalidDataException($"Expected one copy of {path}, got {files.Count}.");
        return files[0];
    });
    foreach (var (method, body) in reference)
        if (!packed.Remove(method, out var other) || other != body)
            throw new InvalidDataException($"Missing or different {framework} method: {method}");
    if (packed.Count != 0) throw new InvalidDataException($"Additional methods in {framework}: {string.Join(", ", packed.Keys)}");
    Console.WriteLine($"{framework} matches {reference.Count} gate-build methods.");
}

static Dictionary<string, string> LoadBuild(string label, Func<string, byte[]> read)
{
    var context = new AssemblyLoadContext(label);
    Assembly Load(string name)
    {
        var bytes = read(name);
        Console.WriteLine($"{label} {name}.dll SHA-256 {Convert.ToHexStringLower(SHA256.HashData(bytes))}");
        return context.LoadFromStream(new MemoryStream(bytes));
    }

    var hashing = Load(core);
    var schemes = Load(ethereum);
    var api = schemes.GetType(verifier) ?? throw new TypeLoadException(verifier);
    var scalar = schemes.GetType(verifier + "Core") ?? throw new TypeLoadException(verifier + "Core");
    var vector = schemes.GetType(verifier + "Vector") ?? throw new TypeLoadException(verifier + "Vector");
    var keccak = hashing.GetType(core + ".Hashing.Keccak") ?? throw new TypeLoadException(core + ".Hashing.Keccak");
    var methods = new Dictionary<string, string>();
    const BindingFlags flags = BindingFlags.Static | BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.DeclaredOnly;
    foreach (var type in new[] { scalar, api, vector, keccak })
    {
        foreach (var method in type.GetMethods(flags))
        {
            var body = method.GetMethodBody() ?? throw new InvalidDataException($"Missing IL for {method}.");
            var il = body.GetILAsByteArray() ?? throw new InvalidDataException($"Missing bytes for {method}.");
            var locals = string.Join(", ", body.LocalVariables);
            methods.Add($"{type}.{method}", $"{method.Attributes} {method.MethodImplementationFlags} {body.InitLocals} {locals} {Convert.ToHexString(il)}");
        }
    }
    if (api.GetMethods(flags).Count(m => m.Name == "Verify" && m.IsPublic) != 1)
        throw new InvalidDataException($"Expected one public {verifier}.Verify overload.");
    var verify = api.GetMethods(flags).Single(m => m.Name == "VerifyScalar" && m.IsPublic);
    var bytes = verify.GetMethodBody()?.GetILAsByteArray();
    // ldarg.0, ldarg.1, ldarg.2, call <scalar Verify>, ret
    if (bytes is not [0x02, 0x03, 0x04, 0x28, _, _, _, _, 0x2a] ||
        verify.Module.ResolveMethod(BitConverter.ToInt32(bytes, 4)) != scalar.GetMethod("Verify", flags))
        throw new InvalidDataException($"Expected a direct call to {scalar}.Verify.");
    return methods;
}
