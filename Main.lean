/- CEP:FILE: Main.lean
CEP:WHAT: Command-line entry point: the deterministic self-test runner of
  design.md 13 (--self-test) and the independent certificate-verification
  pipeline over L0 source files (--check with the research, strict, or certified
  profile).
CEP:WHY: standards.md chapter 50 requires a --self-test gate with an exit-code
  contract; design.md 5.3 requires independent certificate verification to be
  runnable outside the authoring environment.
CEP:CLASS: CEP-2
CEP:STATUS: complete
CEP:FAILURE: Returns 0 when everything passes, 1 on failed expectations or
  rejected certificates, 2 on file errors, 3 on usage errors; no panics.
CEP:ASSUMES: UTF-8 input files in the design.md 3 surface grammar.
CEP:COST: Linear in input size plus the kernel walk per theorem certificate.
CEP:EVIDENCE: design.md 5.3, 7.5, 13; standards.md 50.1, 50.6; L0.Tests.
-/

import L0

open L0

/-- Emit one diagnostic line, deterministically rendered. -/
def Main.emit (d : Diagnostic) : IO Unit := do
  IO.println (Diag.render d)

/-- The independent verification pipeline over one parsed program: build the
environment, run the dependency and trust audits, then verify every theorem
certificate with the kernel under the requested profile. -/
def Main.runCheck (profile : Profile) (src : String) : IO UInt32 := do
  match Parser.parse src with
  | .error d => do
      IO.println (Diag.render d)
      return 1
  | .ok parsed => do
      let envOpt := Env.build parsed.decls
      match envOpt.1 with
      | none => do
          envOpt.2.forM Main.emit
          return 1
      | some _ => do
          envOpt.2.forM Main.emit
          let audit := Env.validate parsed.decls ++ Stdlib.audit parsed.decls
          audit.forM Main.emit
          let kernel : Kernel :=
            { env := parsed.decls, logics := [.constructive, .classical, .linear], profile := profile }
          let mut failures := 0
          for d in parsed.decls do
            if d.kind = DeclKind.theoremD then
              match d.cert with
              | none => do
                  IO.println s!"{d.name}: theorem without certificate"
                  failures := failures + 1
              | some c => do
                  let v := Kernel.Check kernel [] [] c c.target
                  let diags := Kernel.checkDiagnostics kernel [] [] c c.target
                  let st := Kernel.status kernel c
                  diags.forM Main.emit
                  let profileName := match profile with
                    | .research => "research"
                    | .strict => "strict"
                    | .certified => "certified"
                  let verdictLine := match v with
                    | .valid => s!"{d.name}: VALID ({profileName}) status={Diag.statusLabelOf st}"
                    | .invalid => s!"{d.name}: INVALID ({profileName}) status={Diag.statusLabelOf st}"
                  IO.println verdictLine
                  if !(v = Verdict.valid) then
                    failures := failures + 1
          return (if failures == 0 then 0 else 1)

/-- Usage text. -/
def Main.usage : String :=
"usage: l0 --self-test | l0 --check [--profile research|strict|certified] <file>"

/-- Entry point. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["--self-test"] | ["-t"] => Tests.run
  | "--check" :: rest =>
      let (profile, files) :=
        match rest with
        | "--profile" :: p :: files =>
            (match p with
             | "strict" => Profile.strict
             | "certified" => Profile.certified
             | _ => Profile.research, files)
        | files => (Profile.research, files)
      match files with
      | [path] => do
          try
            let src <- IO.FS.readFile path
            Main.runCheck profile src
          catch _ =>
            IO.println s!"error: cannot read file {path}"
            return 2
      | _ => do
          IO.println Main.usage
          return 3
  | _ => do
      IO.println Main.usage
      return 3
