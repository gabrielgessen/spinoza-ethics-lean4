/-
  Provenance.lean — Layer 1 Verifier for Spinoza's Ethics (Part I)

  Loads the frozen public-domain text snapshot (`data/snapshot.json`) at compile time and proves:
    1. Every frozen source document has a valid 64-char lowercase hex SHA-256 hash.
    2. All source IDs and claim IDs are unique.
    3. Every claim references a frozen source present in `sources`.
    4. Every quoted phrase appears VERBATIM inside the frozen passage text at the exact 0-based Unicode offset.
    5. Pure kernel-checked soundness theorems guarantee the validator rejects empty quotes or mismatched slices.
-/
import Lean

namespace SpinozaEthics.Provenance

structure SourceDoc where
  id : String
  title : String
  translator : String
  url : String
  sha256 : String
  bytes : Nat
  deriving Repr, Lean.FromJson

structure Claim where
  id : String
  module : String
  sourceId : String
  part : Nat
  ref : String
  kind : String
  offset : Nat
  quote : String
  passageText : String
  summary : String
  deriving Repr, Lean.FromJson

structure Snapshot where
  schemaVersion : Nat
  frozenAtUtc : String
  edition : String
  sources : List SourceDoc
  claims : List Claim
  deriving Repr, Lean.FromJson

local elab "include_str_rel " path:str : term => do
  let filePath := System.FilePath.mk (← Lean.MonadLog.getFileName)
  let baseDir := filePath.parent.getD (System.FilePath.mk ".")
  let target := baseDir / path.getString
  let contents ← IO.FS.readFile target
  return Lean.mkStrLit contents

def rawSnapshot : String := include_str_rel "../data/snapshot.json"

def parsedSnapshot : Except String Snapshot :=
  Lean.Json.parse rawSnapshot >>= Lean.fromJson?

def isHexLower (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

def sha256Valid (s : String) : Bool :=
  s.length == 64 && s.toList.all isHexLower

def sourceValid (s : SourceDoc) : Bool :=
  !s.id.isEmpty && !s.title.isEmpty && !s.url.isEmpty && s.bytes > 0 && sha256Valid s.sha256

/-- Checks verbatim substring match using Unicode code points at 0-based `offset`. -/
def quoteMatchesAt (passageText quote : String) (offset : Nat) : Bool :=
  !quote.isEmpty &&
  offset + quote.toList.length ≤ passageText.toList.length &&
  (passageText.toList.drop offset).take quote.toList.length == quote.toList

def claimValid (sourceIds : List String) (c : Claim) : Bool :=
  !c.id.isEmpty &&
  !c.module.isEmpty &&
  sourceIds.contains c.sourceId &&
  c.part > 0 &&
  !c.ref.isEmpty &&
  !c.kind.isEmpty &&
  quoteMatchesAt c.passageText c.quote c.offset

def allUnique [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !xs.contains x && allUnique xs

def snapshotValid (snap : Snapshot) : Bool :=
  snap.schemaVersion == 1 &&
  !snap.sources.isEmpty &&
  !snap.claims.isEmpty &&
  allUnique (snap.sources.map SourceDoc.id) &&
  snap.sources.all sourceValid &&
  allUnique (snap.claims.map Claim.id) &&
  snap.claims.all (claimValid (snap.sources.map SourceDoc.id))

-- ============================================================================
-- Pure kernel-checked soundness properties of the verifier
-- ============================================================================

theorem quoteMatchesAt_rejects_empty (passageText : String) (offset : Nat) :
    quoteMatchesAt passageText "" offset = false := by
  simp [quoteMatchesAt]

theorem quoteMatchesAt_implies_in_bounds {passageText quote : String} {offset : Nat}
    (h : quoteMatchesAt passageText quote offset = true) :
    offset + quote.toList.length ≤ passageText.toList.length := by
  unfold quoteMatchesAt at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

theorem quoteMatchesAt_implies_verbatim_slice {passageText quote : String} {offset : Nat}
    (h : quoteMatchesAt passageText quote offset = true) :
    (passageText.toList.drop offset).take quote.toList.length = quote.toList := by
  unfold quoteMatchesAt at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

-- ============================================================================
-- Compile-time verification over the frozen Spinoza Ethics snapshot
-- ============================================================================

theorem frozenSnapshotVerified :
    (match parsedSnapshot with
     | .error _ => false
     | .ok snap => snapshotValid snap) = true := by
  native_decide

#eval
  match parsedSnapshot with
  | .error e => s!"SNAPSHOT ERROR: {e}"
  | .ok snap =>
      s!"PROVENANCE OK: {snap.claims.length} verbatim-anchored claims verified across {snap.sources.length} frozen source(s) ({snap.edition}, frozen {snap.frozenAtUtc})"

end SpinozaEthics.Provenance
