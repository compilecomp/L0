/- CEP:FILE: L0.lean
CEP:WHAT: Root module of the L0 formalization; imports every component in
  dependency order and exposes the repository marker string.
CEP:WHY: One import point keeps the build graph explicit and the component list
  auditable against the documentation index.
CEP:CLASS: CC
CEP:STATUS: complete
CEP:FAILURE: Import failures surface at build time.
CEP:ASSUMES: All imported modules are present in the repository.
CEP:COST: Import-time only.
CEP:EVIDENCE: the import list below mirrors docs/ and the README component table.
-/

import L0.Basic
import L0.TypeCheck
import L0.Cert
import L0.Diag
import L0.Axiom
import L0.Env
import L0.Parser
import L0.Rules
import L0.Kernel
import L0.Stdlib
import L0.Tests
import L0.Smoke
import L0.Soundness
import L0.HigherOrder
import L0.Search
import L0.Report
import L0.Generate
import L0.LST
import L0.LSTSem
import L0.Algebra
import L0.Expr
import L0.CoreCalc
import L0.Complexity
import L0.Machine
import L0.ISA
import L0.Memory
import L0.Runtime
import L0.Verify
import L0.Explore
import L0.SmT
import L0.CertKernel
import L0.SemModel
import L0.Adapters
import L0.ProgSem
import L0.Coverage
import L0.StateMem
import L0.Invariants
import L0.Concurrency
import L0.Distributed
import L0.Reliability
import L0.Liveness
import L0.LivenessCheck
import L0.Protocol
import L0.Security
import L0.Privacy

namespace L0

def rootMarker : String := "L0 formalization: foundation, machine, algebra, verification, program semantics, invariants, contracts, liveness, concurrency, distributed systems, protocol, security, privacy, and reliability"

end L0
