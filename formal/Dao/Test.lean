import Dao.Test.Axioms
import Dao.Test.ReadingClient
import Dao.Test.ResponseClient
import Dao.Test.BookingClient
import Dao.Test.SpineSharpness
import Dao.Test.SpineChallengeContract

/-!
# Canonical `Dao.Test` Acceptance & Axiom Audit Driver

Root test driver referenced by `testDriver = "DaoTest"` in `formal/lakefile.toml`.
-/

-- A client of the emitted bytes needs these propositions even if the declarations
-- keep their names and axiom budgets. Elaboration checks the consumer's types.
open Dao.Alignment.Runtime.VerdictWasmModule Dao.Alignment.Runtime.WasmCodec in
example :
    (∃ ids, decodeModuleSections verifiedVerdictWasmBytes = some ids ∧ ¬ (2 ∈ ids)) ∧
    decodeModule verifiedVerdictWasmBytes = some verifiedVerdictWasmModule ∧
    scanWasmZeroFloat verifiedVerdictWasmBytes = true :=
  ⟨verifiedVerdictWasm_zero_imports, verifiedVerdictWasm_roundtrip, verifiedVerdictWasm_zero_floats⟩
