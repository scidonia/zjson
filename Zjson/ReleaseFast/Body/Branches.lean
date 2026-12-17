/-
# The pol and nopol staging-to-walk branches

R2 proved the empty-escape branch and named the pol and nopol rows in
`Staging.remainingBranches`. Both are the same agreement statement with a
different configuration; the only body input is the oracle. The pol arm takes
the safety premise directly. The nopol arm derives it from the prefilter
soundness and `any_hi = false`, with the prefilter and per-body UTF-8 facts
visible in its signature.
-/
import Zjson.ReleaseFast.Body.Oracle
import Zjson.ReleaseFast.Pin.Interface
import Zjson.ReleaseFast.Staging.Entry

set_option autoImplicit false

namespace Zjson.ReleaseFast.Body

open LeanLLVM
open LeanLLVM.JSON
open Zjson.ParserProof
open Zjson.ParserProof.Core
open Zjson.ParserProof.Stage1
open Zjson.ParserProof.ModelFull
open Zjson.ParserProof.Agreement
open Zjson.ReleaseFast.Pin
open Zjson.ReleaseFast.Staging

/-- The pol branch: under the named safety premise, the policy export's
acceptance is the reference's acceptance. -/
theorem staging_to_walk_pol {a : AdapterInput} {st : Staged} (hpre : AdapterPre a)
    (hrun : StageRun a (.staged st)) (hsafe : StagedBodySafe st) :
    (walkFull (stagedEntryInput stagedCfgPol st) (stagedState st)).res = .ok ↔
      ∃ tape, parseBytes Limits.default (docBytes (stagedState st) st.n) = .ok tape := by
  simpa [stagedEntryInput, stagedBase] using
    scored_accepts_iff (staged_scoredPre stagedCfgPol hpre hrun)
      (bodyOracle_of_stagedBodySafe hsafe)

/-- The nopol branch: the same equivalence with the prefilter soundness and the
per-body UTF-8 fact visible instead of the combined safety premise. -/
theorem staging_to_walk_nopol {a : AdapterInput} {st : Staged} (hpre : AdapterPre a)
    (hrun : StageRun a (.staged st)) (hspan : StagedBodySpan st)
    (hutf : StagedBodyUtf8 st) (hpref : StagedPrefilterSound st)
    (hany : st.anyHi = false) :
    (walkFull (stagedEntryInput stagedCfgNopol st) (stagedState st)).res = .ok ↔
      ∃ tape, parseBytes Limits.default (docBytes (stagedState st) st.n) = .ok tape := by
  have hsafe : StagedBodySafe st := stagedBodySafe_of_prefilter hspan hutf hpref hany
  simpa [stagedEntryInput, stagedBase] using
    scored_accepts_iff (staged_scoredPre stagedCfgNopol hpre hrun)
      (bodyOracle_of_stagedBodySafe hsafe)

end Zjson.ReleaseFast.Body
