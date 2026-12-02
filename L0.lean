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
import L0.Smoke
import L0.TypeCheck
import L0.Cert
import L0.Axiom
import L0.Diag
import L0.Env
import L0.Parser
import L0.Rules
import L0.Kernel
import L0.Stdlib
import L0.Tests
import L0.Soundness

namespace L0

def rootMarker : String := "L0 foundation formalization"

end L0
