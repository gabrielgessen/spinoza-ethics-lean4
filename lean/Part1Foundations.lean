/-
  Part1Foundations.lean — Formal Verification of Spinoza's Ethics, Part I (E1D1–E1D8, E1A1–E1A7, E1P1–E1P15)

  Methodology:
    1. Encode Spinoza's Definitions (I–VIII) and Axioms (I–VII) faithfully over an abstract `SpinozaModel`.
    2. For each Proposition I–XV:
       - If it follows directly from Spinoza's stated premises, prove it in Lean 4's pure kernel.
       - If a hidden/unstated premise is required, prove a CONCRETE FINITE COUNTERMODEL showing all
         stated premises hold while the proposition is `False`, then state the minimal hidden axiom
         explicitly and prove the repaired proposition.
    3. Conclude by proving:
       - E1P14 (Substance Monism) and E1P15 (Everything is in God) from the complete repaired axiom set.
       - Satisfiability (`full_part1_repaired_system_consistent`): a concrete model satisfying ALL stated + hidden
         axioms simultaneously, guaranteeing the repaired system is non-vacuously consistent.

  Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace SpinozaEthics.Part1Foundations

-- ============================================================================
-- 1. Core Ontology & Spinoza's Definitions (E1D1–E1D8)
-- ============================================================================

structure SpinozaModel where
  Entity : Type
  Attr : Type
  Exists : Entity → Prop
  In : Entity → Entity → Prop
  ConceivedThrough : Entity → Entity → Prop
  Causes : Entity → Entity → Prop
  PreventsExistence : Entity → Entity → Prop
  HasAttr : Entity → Attr → Prop
  InCommon : Entity → Entity → Prop
  LimitedBy : Entity → Entity → Prop
  SameNature : Entity → Entity → Prop
  EssenceInvolvesExistence : Entity → Prop
  ConceivableAsNonExistent : Entity → Prop

namespace SpinozaModel

/-- E1D1: Self-caused — essence involves existence (only conceivable as existent). -/
def SelfCaused (M : SpinozaModel) (x : M.Entity) : Prop :=
  M.EssenceInvolvesExistence x ∧ ¬ M.ConceivableAsNonExistent x

/-- E1D2: Finite after its kind — can be limited by another thing of the same nature. -/
def FiniteAfterKind (M : SpinozaModel) (x : M.Entity) : Prop :=
  ∃ y, y ≠ x ∧ M.SameNature x y ∧ M.LimitedBy x y

/-- E1D3: Substance — in itself, conceived through itself, independently of any other conception. -/
def Substance (M : SpinozaModel) (x : M.Entity) : Prop :=
  M.In x x ∧ M.ConceivedThrough x x ∧ (∀ y, y ≠ x → ¬ M.ConceivedThrough x y)

/-- Helper for E1D5: `m` is a mode of substance `s`. -/
def ModeOf (M : SpinozaModel) (m s : M.Entity) : Prop :=
  m ≠ s ∧ M.Substance s ∧ M.In m s ∧ M.ConceivedThrough m s

/-- E1D5: Mode — modification of a substance (exists in, and is conceived through, something other). -/
def Mode (M : SpinozaModel) (m : M.Entity) : Prop :=
  ∃ s, M.ModeOf m s

/-- E1D6: God — a substance possessing every attribute in the model's attribute universe `M.Attr`.
    Scope note: `∀ a : M.Attr, M.HasAttr x a` formalizes absolute completeness across all
    attributes without restricting `M.Attr` to be finite; our consistency witness below uses
    `Attr := Bool` (2 attributes: Thought and Extension), and the identical construction lifts
    directly to any infinite `Attr` type (e.g., `Nat`) because `HasAttr := fun x _ => x = false`
    holds uniformly for every `a : Attr`. -/
def God (M : SpinozaModel) (x : M.Entity) : Prop :=
  M.Substance x ∧ ∀ a : M.Attr, M.HasAttr x a

/-- E1D7: Free — self-caused and determined to exist/act by itself alone. -/
def Free (M : SpinozaModel) (x : M.Entity) : Prop :=
  M.SelfCaused x ∧ ∀ y, M.Causes y x → y = x

/-- E1D8: Eternal — existence follows solely from essence/definition. -/
def Eternal (M : SpinozaModel) (x : M.Entity) : Prop :=
  M.EssenceInvolvesExistence x

/-- Ontological/conceptual priority used in E1P1: `y` depends on `x`, and `x` does not depend on `y`. -/
def PriorByNature (M : SpinozaModel) (x y : M.Entity) : Prop :=
  M.In y x ∧ M.ConceivedThrough y x ∧ ¬ M.ConceivedThrough x y

end SpinozaModel

-- ============================================================================
-- 2. Spinoza's Stated Axioms (E1A1–E1A7)
-- ============================================================================

/-- Faithfully encodes Axioms I–V and VII (Ax VI is epistemic correspondence, unused in E1P1–15).
    Scope note on E1A3 (`ax3`): encodes the positive clause of E1A3 ("from a given definite cause
    an effect necessarily follows"). The converse clause ("if there be no definite cause, it is
    impossible that an effect should follow") is not used in E1P1–E1P15; the distinct Principle of
    Sufficient Reason for substances required by E1P7 ("every substance has a cause") is surfaced
    explicitly as hidden premise `H4_PSRSubstance`. -/
structure StatedAxioms (M : SpinozaModel) : Prop where
  ax1 : ∀ x, M.Exists x → M.In x x ∨ ∃ y, y ≠ x ∧ M.In x y
  ax2 : ∀ x, (¬ ∃ y, y ≠ x ∧ M.ConceivedThrough x y) → M.ConceivedThrough x x
  ax3 : ∀ c e, M.Causes c e → M.Exists e
  ax4 : ∀ c e, M.Causes c e → M.ConceivedThrough e c
  ax5 : ∀ x y, ¬ M.InCommon x y → ¬ M.ConceivedThrough x y ∧ ¬ M.ConceivedThrough y x
  ax7 : ∀ x, M.ConceivableAsNonExistent x → ¬ M.EssenceInvolvesExistence x

-- ============================================================================
-- 3. Explicit Hidden Premises (Surfaced by Lean's Kernel)
-- ============================================================================

/-- H1 (Shared-Attribute Commonality): Two substances have something in common iff they share an attribute. -/
def H1_SharedAttrCommonality (M : SpinozaModel) : Prop :=
  ∀ s1 s2, M.Substance s1 → M.Substance s2 →
    (M.InCommon s1 s2 ↔ ∃ a, M.HasAttr s1 a ∧ M.HasAttr s2 a)

/-- H2 (Identity of Indiscernibles for Substances): Distinct substances differ in attributes or in modes. -/
def H2_IdentityOfIndiscernibles (M : SpinozaModel) : Prop :=
  ∀ s1 s2, M.Substance s1 → M.Substance s2 → s1 ≠ s2 →
    (∃ a, M.HasAttr s1 a ≠ M.HasAttr s2 a) ∨ (∃ m, M.ModeOf m s1 ≠ M.ModeOf m s2)

/-- H3 (Attribute-Essence Uniqueness): No single attribute constitutes the essence of two distinct
    substances. Scope note: `H3_AttrUniqueness` is an axiomatic replacement of E1P5 (corresponding
    to Don Garrett's essence-constitution reading of E1D4/E1P5, where each attribute constitutes the
    essence of at most one substance), rather than a derivation from E1P4 (which Leibniz's 1678
    countermodel shows is unprovable). -/
def H3_AttrUniqueness (M : SpinozaModel) : Prop :=
  ∀ s1 s2 a, M.Substance s1 → M.Substance s2 → M.HasAttr s1 a → M.HasAttr s2 a → s1 = s2

/-- H4 (Principle of Sufficient Reason for Substances + Self-Causation Bridge):
    Every substance has a cause, and a self-caused thing's essence involves existence (and it exists). -/
structure H4_PSRSubstance (M : SpinozaModel) : Prop where
  every_substance_has_cause : ∀ s, M.Substance s → ∃ c, M.Causes c s
  self_cause_involves_existence : ∀ s, M.Causes s s → M.EssenceInvolvesExistence s
  essence_existence_actual : ∀ s, M.EssenceInvolvesExistence s → M.Exists s

/-- H5 (Substance-Limit Closure): Anything of the same nature limiting a substance is itself a substance
    sharing an attribute with it. -/
def H5_SubstanceLimitClosure (M : SpinozaModel) : Prop :=
  ∀ s y, M.Substance s → M.SameNature s y → M.LimitedBy s y →
    M.Substance y ∧ ∃ a, M.HasAttr s a ∧ M.HasAttr y a

/-- H6 (E1P11 Proof 2 — Non-Vacuous PSR for Non-Existence + Consistency of God):
    Formalizes Spinoza's Second Proof of E1P11 without smuggling `∃ g, M.God g` when
    `StatedAxioms` are absent:
      1. `prevention_is_causal`: any external entity preventing a substance from existing must
         causally act upon it.
      2. `god_exists_unless_externally_prevented`: because God's essence involves no internal
         contradiction, if no external entity can prevent any substance from existing, then a
         divine substance exists.
    Notice that the antecedent quantifies over `M.Substance s`, NOT `M.God g`, so it cannot fire
    vacuously when `¬ ∃ g, M.God g`. The kernel-checked `example` immediately below proves that
    `H6_OntologicalPSR M` ALONE does NOT entail `∃ g, M.God g` without `StatedAxioms M`. -/
structure H6_OntologicalPSR (M : SpinozaModel) : Prop where
  prevention_is_causal : ∀ y s, M.Substance s → M.PreventsExistence y s → M.Causes y s
  god_exists_unless_externally_prevented :
    (∀ s y, M.Substance s → y ≠ s → ¬ M.PreventsExistence y s) →
    ∃ g, M.God g ∧ M.Exists g

/-- Non-vacuity check: `H6_OntologicalPSR M` alone does NOT entail `∃ g, M.God g` when
    `StatedAxioms M` (specifically E1A4 + E1D3 / E1P6 Cor.) are absent. -/
example : ∃ M : SpinozaModel, H6_OntologicalPSR M ∧ ¬ ∃ g, M.God g := by
  let M : SpinozaModel := {
    Entity := Bool
    Attr := Unit
    Exists := fun _ => True
    In := fun x y => x = y
    ConceivedThrough := fun x y => x = y
    Causes := fun y s => y ≠ s
    PreventsExistence := fun y s => y ≠ s
    HasAttr := fun _ _ => False
    InCommon := fun _ _ => False
    LimitedBy := fun _ _ => False
    SameNature := fun x y => x = y
    EssenceInvolvesExistence := fun _ => False
    ConceivableAsNonExistent := fun _ => True
  }
  have hSubFalse : M.Substance false := ⟨rfl, rfl, fun y hne heq => hne heq.symm⟩
  refine ⟨M, ?_, ?_⟩
  · exact {
      prevention_is_causal := fun _ _ _ h => h
      god_exists_unless_externally_prevented := fun h =>
        False.elim (h false true hSubFalse (by decide) (by decide))
    }
  · rintro ⟨_, _, hAll⟩
    exact hAll ()

/-- H7 (No Bare Substance — E1P10 Scholium): Every substance possesses at least one attribute. -/
def H7_NoBareSubstance (M : SpinozaModel) : Prop :=
  ∀ s, M.Substance s → ∃ a, M.HasAttr s a

/-- H8 (Exhaustive Substance/Mode Ontology — used in E1P4 & E1P15):
    Everything that exists is either a substance or a mode of some substance. -/
def H8_ExhaustiveOntology (M : SpinozaModel) : Prop :=
  ∀ x, M.Exists x → M.Substance x ∨ M.Mode x

-- ============================================================================
-- 4. Proposition-by-Proposition Formal Audit (E1P1 – E1P15)
-- ============================================================================

-- ----------------------------------------------------------------------------
-- PROP. I: Substance is by nature prior to its modifications.
-- STATUS: VERIFIED DIRECTLY (0 hidden premises; uses Def III & Def V).
-- ----------------------------------------------------------------------------

theorem e1p1_substance_prior_to_modes (M : SpinozaModel) {m s : M.Entity}
    (hm : M.ModeOf m s) : M.PriorByNature s m := by
  rcases hm with ⟨hne, hsub, hin, hconc⟩
  refine ⟨hin, hconc, ?_⟩
  exact hsub.2.2 m hne

-- ----------------------------------------------------------------------------
-- PROP. II: Two substances with different attributes have nothing in common.
-- STATUS: GAP FOUND (Converse of Ax V / Shared-Attribute definition missing).
-- ----------------------------------------------------------------------------

/-- Countermodel #1: All StatedAxioms hold, two substances have completely disjoint attributes,
    yet `InCommon s1 s2` is `True` — proving E1P2 does NOT follow from Def III + Axioms I–VII alone. -/
theorem e1p2_gap_countermodel :
    ∃ M : SpinozaModel,
      StatedAxioms M ∧
      ∃ s1 s2 : M.Entity,
        s1 ≠ s2 ∧ M.Substance s1 ∧ M.Substance s2 ∧
        (∀ a, ¬ (M.HasAttr s1 a ∧ M.HasAttr s2 a)) ∧
        M.InCommon s1 s2 := by
  let M : SpinozaModel := {
    Entity := Bool
    Attr := Bool
    Exists := fun _ => True
    In := fun x y => x = y
    ConceivedThrough := fun x y => x = y
    Causes := fun _ _ => False
    PreventsExistence := fun _ _ => False
    HasAttr := fun x a => x = a
    InCommon := fun _ _ => True
    LimitedBy := fun _ _ => False
    SameNature := fun x y => x = y
    EssenceInvolvesExistence := fun _ => False
    ConceivableAsNonExistent := fun _ => True
  }
  refine ⟨M, ?_, false, true, by decide, ?_, ?_, ?_, trivial⟩
  · exact {
      ax1 := fun x _ => Or.inl rfl
      ax2 := fun _ _ => rfl
      ax3 := fun _ _ h => False.elim h
      ax4 := fun _ _ h => False.elim h
      ax5 := fun _ _ h => False.elim (h trivial)
      ax7 := fun _ _ h => h
    }
  · exact ⟨rfl, rfl, fun y hne heq => hne heq.symm⟩
  · exact ⟨rfl, rfl, fun y hne heq => hne heq.symm⟩
  · intro a ⟨h1, h2⟩
    cases a <;> cases h1 <;> cases h2

/-- Bonus structural finding: Spinoza's actual proof of E1P2 ("each is conceived through itself")
    never uses "different attributes"! If you supply the converse of Ax V instead of H1, it
    over-proves that ANY two distinct substances have nothing in common, even with identical attributes. -/
theorem e1p2_converse_ax5_overproves (M : SpinozaModel)
    (hConvAx5 : ∀ x y, M.InCommon x y → M.ConceivedThrough x y ∨ M.ConceivedThrough y x)
    {s1 s2 : M.Entity} (hne : s1 ≠ s2) (hs1 : M.Substance s1) (hs2 : M.Substance s2) :
    ¬ M.InCommon s1 s2 := by
  intro hcomm
  rcases hConvAx5 s1 s2 hcomm with h12 | h21
  · exact hs1.2.2 s2 hne.symm h12
  · exact hs2.2.2 s1 hne h21

/-- E1P2 Repaired cleanly via H1 (Shared-Attribute Commonality). -/
theorem e1p2_repaired (M : SpinozaModel) (h1 : H1_SharedAttrCommonality M)
    {s1 s2 : M.Entity} (hs1 : M.Substance s1) (hs2 : M.Substance s2)
    (hdisj : ∀ a, ¬ (M.HasAttr s1 a ∧ M.HasAttr s2 a)) :
    ¬ M.InCommon s1 s2 := by
  intro hcomm
  rcases (h1 s1 s2 hs1 hs2).mp hcomm with ⟨a, ha1, ha2⟩
  exact hdisj a ⟨ha1, ha2⟩

-- ----------------------------------------------------------------------------
-- PROP. III: Things with nothing in common cannot cause one another.
-- STATUS: VERIFIED DIRECTLY (0 hidden premises; pure Ax IV + Ax V!).
-- ----------------------------------------------------------------------------

theorem e1p3_nothing_in_common_no_causation (M : SpinozaModel) (hAx : StatedAxioms M)
    {x y : M.Entity} (hno : ¬ M.InCommon x y) :
    ¬ M.Causes x y ∧ ¬ M.Causes y x := by
  have hnc := hAx.ax5 x y hno
  exact ⟨fun hxy => hnc.2 (hAx.ax4 x y hxy), fun hyx => hnc.1 (hAx.ax4 y x hyx)⟩

-- ----------------------------------------------------------------------------
-- PROP. IV: Distinct things are distinguished by attributes or modifications.
-- STATUS: GAP FOUND (Identity of Indiscernibles missing from Ax I–VII).
-- ----------------------------------------------------------------------------

/-- Countermodel #2: Two numerically distinct substances with identical attributes and identical
    (empty) modes satisfy all StatedAxioms + H1, proving E1P4 needs Identity of Indiscernibles (H2). -/
theorem e1p4_gap_countermodel :
    ∃ M : SpinozaModel,
      StatedAxioms M ∧ H1_SharedAttrCommonality M ∧
      ∃ s1 s2 : M.Entity,
        s1 ≠ s2 ∧ M.Substance s1 ∧ M.Substance s2 ∧
        (∀ a, M.HasAttr s1 a = M.HasAttr s2 a) ∧
        (∀ m, M.ModeOf m s1 = M.ModeOf m s2) := by
  let M : SpinozaModel := {
    Entity := Bool
    Attr := Unit
    Exists := fun _ => True
    In := fun x y => x = y
    ConceivedThrough := fun x y => x = y
    Causes := fun _ _ => False
    PreventsExistence := fun _ _ => False
    HasAttr := fun _ _ => True
    InCommon := fun _ _ => True
    LimitedBy := fun _ _ => False
    SameNature := fun _ _ => True
    EssenceInvolvesExistence := fun _ => False
    ConceivableAsNonExistent := fun _ => True
  }
  refine ⟨M, ?_, ?_, false, true, by decide, ?_, ?_, fun _ => rfl, ?_⟩
  · exact {
      ax1 := fun _ _ => Or.inl rfl
      ax2 := fun _ _ => rfl
      ax3 := fun _ _ h => False.elim h
      ax4 := fun _ _ h => False.elim h
      ax5 := fun _ _ h => False.elim (h trivial)
      ax7 := fun _ _ h => h
    }
  · intro _ _ _ _
    exact ⟨fun _ => ⟨(), trivial, trivial⟩, fun _ => trivial⟩
  · exact ⟨rfl, rfl, fun y hne heq => hne heq.symm⟩
  · exact ⟨rfl, rfl, fun y hne heq => hne heq.symm⟩
  · intro m
    apply propext
    constructor
    · rintro ⟨hne, _, heq, _⟩; exact False.elim (hne heq)
    · rintro ⟨hne, _, heq, _⟩; exact False.elim (hne heq)

-- ----------------------------------------------------------------------------
-- PROP. V: No two distinct substances can share an attribute.
-- STATUS: FAMOUS LEIBNIZ 1678 BUG PROVED BY FINITE COUNTERMODEL!
-- ----------------------------------------------------------------------------

/-- Countermodel #3 (Leibniz's 1678 Objection):
    Two substances `false` (attributes `{0, 1}`) and `true` (attributes `{0, 2}`) satisfy:
      - ALL StatedAxioms (I–VII)
      - H1 (Shared-Attribute Commonality -> E1P2 holds!)
      - H2 (Identity of Indiscernibles -> E1P4 holds: they DO differ in attributes `1` and `2`!)
      - E1P1 and E1P3 hold!
    Yet BOTH share attribute `0`, refuting E1P5! -/
theorem e1p5_leibniz_countermodel :
    ∃ M : SpinozaModel,
      StatedAxioms M ∧
      H1_SharedAttrCommonality M ∧
      H2_IdentityOfIndiscernibles M ∧
      ∃ (s1 s2 : M.Entity) (a : M.Attr),
        s1 ≠ s2 ∧ M.Substance s1 ∧ M.Substance s2 ∧ M.HasAttr s1 a ∧ M.HasAttr s2 a := by
  let hasA : Bool → Fin 3 → Prop
    | false, a => a = ⟨0, by decide⟩ ∨ a = ⟨1, by decide⟩
    | true,  a => a = ⟨0, by decide⟩ ∨ a = ⟨2, by decide⟩
  let M : SpinozaModel := {
    Entity := Bool
    Attr := Fin 3
    Exists := fun _ => True
    In := fun x y => x = y
    ConceivedThrough := fun x y => x = y
    Causes := fun _ _ => False
    PreventsExistence := fun _ _ => False
    HasAttr := hasA
    InCommon := fun x y => ∃ a, hasA x a ∧ hasA y a
    LimitedBy := fun _ _ => False
    SameNature := fun x y => ∃ a, hasA x a ∧ hasA y a
    EssenceInvolvesExistence := fun _ => False
    ConceivableAsNonExistent := fun _ => True
  }
  refine ⟨M, ?_, ?_, ?_, false, true, ⟨0, by decide⟩, by decide, ?_, ?_, Or.inl rfl, Or.inl rfl⟩
  · exact {
      ax1 := fun _ _ => Or.inl rfl
      ax2 := fun _ _ => rfl
      ax3 := fun _ _ h => False.elim h
      ax4 := fun _ _ h => False.elim h
      ax5 := fun x y hno => by
        constructor
        · intro heq; subst heq
          apply hno
          cases x <;> exact ⟨⟨0, by decide⟩, Or.inl rfl, Or.inl rfl⟩
        · intro heq; subst heq
          apply hno
          cases y <;> exact ⟨⟨0, by decide⟩, Or.inl rfl, Or.inl rfl⟩
      ax7 := fun _ _ h => h
    }
  · intro _ _ _ _; exact Iff.rfl
  · intro s1 s2 _ _ hne
    left
    cases s1 <;> cases s2
    · exact False.elim (hne rfl)
    · refine ⟨⟨1, by decide⟩, ?_⟩
      intro heq
      have hT : M.HasAttr false ⟨1, by decide⟩ := Or.inr rfl
      rw [heq] at hT
      rcases hT with h0 | h2
      · cases h0
      · cases h2
    · refine ⟨⟨1, by decide⟩, ?_⟩
      intro heq
      have hT : M.HasAttr false ⟨1, by decide⟩ := Or.inr rfl
      rw [← heq] at hT
      rcases hT with h0 | h2
      · cases h0
      · cases h2
    · exact False.elim (hne rfl)
  · exact ⟨rfl, rfl, fun y hne heq => hne heq.symm⟩
  · exact ⟨rfl, rfl, fun y hne heq => hne heq.symm⟩

/-- The Fatal Single-Attribute Dilemma (Part A):
    Assuming each substance has at most one attribute DOES fix E1P5 from E1P4 (when modes are set aside)... -/
theorem e1p5_from_attr_distinction_and_single_attr (M : SpinozaModel)
    (hAttrDist : ∀ s1 s2, M.Substance s1 → M.Substance s2 → s1 ≠ s2 →
        ∃ a, M.HasAttr s1 a ≠ M.HasAttr s2 a)
    (hSingle : ∀ s a1 a2, M.Substance s → M.HasAttr s a1 → M.HasAttr s a2 → a1 = a2)
    {s1 s2 : M.Entity} {a : M.Attr}
    (hs1 : M.Substance s1) (hs2 : M.Substance s2)
    (ha1 : M.HasAttr s1 a) (ha2 : M.HasAttr s2 a) :
    s1 = s2 := by
  apply Classical.byContradiction
  intro hne
  rcases hAttrDist s1 s2 hs1 hs2 hne with ⟨b, hdiff⟩
  apply hdiff
  apply propext
  constructor
  · intro hb1
    have hba : b = a := hSingle s1 b a hs1 hb1 ha1
    rw [hba]; exact ha2
  · intro hb2
    have hba : b = a := hSingle s2 b a hs2 hb2 ha2
    rw [hba]; exact ha1

/-- The Fatal Single-Attribute Dilemma (Part B):
    ...HOWEVER, assuming each substance has at most one attribute makes God (Def VI) IMPOSSIBLE
    whenever at least two distinct attributes exist (e.g., Thought and Extension)! -/
theorem e1p5_single_attr_fix_kills_god (M : SpinozaModel)
    (hTwoAttrs : ∃ a1 a2 : M.Attr, a1 ≠ a2)
    (hSingle : ∀ s a1 a2, M.Substance s → M.HasAttr s a1 → M.HasAttr s a2 → a1 = a2) :
    ¬ ∃ g, M.God g := by
  rintro ⟨g, hgSub, hgAll⟩
  rcases hTwoAttrs with ⟨a1, a2, hne⟩
  exact hne (hSingle g a1 a2 hgSub (hgAll a1) (hgAll a2))

/-- E1P5 Repaired without killing God via H3 (Attribute-Essence Uniqueness). -/
theorem e1p5_repaired (M : SpinozaModel) (h3 : H3_AttrUniqueness M)
    {s1 s2 : M.Entity} {a : M.Attr}
    (hs1 : M.Substance s1) (hs2 : M.Substance s2)
    (ha1 : M.HasAttr s1 a) (ha2 : M.HasAttr s2 a) :
    s1 = s2 :=
  h3 s1 s2 a hs1 hs2 ha1 ha2

-- ----------------------------------------------------------------------------
-- PROP. VI & COROLLARY: No substance can be produced by another substance / anything external.
-- STATUS: SURPRISE FINDING — Spinoza's Corollary proof bypasses Leibniz's E1P5 bug completely!
-- ----------------------------------------------------------------------------

/-- E1P6 via Spinoza's main proof (uses E1P5 + H1 + E1P3). -/
theorem e1p6_via_e1p5 (M : SpinozaModel) (hAx : StatedAxioms M)
    (h1 : H1_SharedAttrCommonality M) (h3 : H3_AttrUniqueness M)
    {s1 s2 : M.Entity} (hne : s1 ≠ s2) (hs1 : M.Substance s1) (hs2 : M.Substance s2) :
    ¬ M.Causes s1 s2 := by
  have hdisj : ∀ a, ¬ (M.HasAttr s1 a ∧ M.HasAttr s2 a) := by
    intro a ⟨ha1, ha2⟩
    exact hne (h3 s1 s2 a hs1 hs2 ha1 ha2)
  have hno := e1p2_repaired M h1 hs1 hs2 hdisj
  exact (e1p3_nothing_in_common_no_causation M hAx hno).1

/-- E1P6 Corollary (Direct Proof — VERIFIED WITH ZERO HIDDEN AXIOMS!):
    Directly from Def III + Ax IV alone, NO external thing (substance OR mode) can cause a substance.
    This completely bypasses E1P1, E1P2, E1P3, E1P4, and Leibniz's E1P5 bug! -/
theorem e1p6_cor_direct_bypasses_leibniz (M : SpinozaModel) (hAx : StatedAxioms M)
    {x s : M.Entity} (hs : M.Substance s) (hne : x ≠ s) :
    ¬ M.Causes x s := by
  intro hc
  have hconc : M.ConceivedThrough s x := hAx.ax4 x s hc
  exact hs.2.2 x hne hconc

-- ----------------------------------------------------------------------------
-- PROP. VII: Existence belongs to the nature of substance.
-- STATUS: GAP FOUND (Principle of Sufficient Reason for substances missing).
-- ----------------------------------------------------------------------------

/-- Countermodel #4: A 1-substance model satisfying ALL StatedAxioms + H1 + H2 + H3 + E1P6 Cor,
    where the substance is an uncaused brute fact whose essence does NOT involve existence. -/
theorem e1p7_gap_countermodel :
    ∃ M : SpinozaModel,
      StatedAxioms M ∧ H1_SharedAttrCommonality M ∧ H2_IdentityOfIndiscernibles M ∧ H3_AttrUniqueness M ∧
      ∃ s : M.Entity, M.Substance s ∧ ¬ M.EssenceInvolvesExistence s := by
  let M : SpinozaModel := {
    Entity := Unit
    Attr := Unit
    Exists := fun _ => True
    In := fun _ _ => True
    ConceivedThrough := fun _ _ => True
    Causes := fun _ _ => False
    PreventsExistence := fun _ _ => False
    HasAttr := fun _ _ => True
    InCommon := fun _ _ => True
    LimitedBy := fun _ _ => False
    SameNature := fun _ _ => True
    EssenceInvolvesExistence := fun _ => False
    ConceivableAsNonExistent := fun _ => True
  }
  refine ⟨M, ?_, ?_, ?_, ?_, (), ?_, id⟩
  · exact {
      ax1 := fun _ _ => Or.inl trivial
      ax2 := fun _ _ => trivial
      ax3 := fun _ _ h => False.elim h
      ax4 := fun _ _ h => False.elim h
      ax5 := fun _ _ h => False.elim (h trivial)
      ax7 := fun _ _ h => h
    }
  · intro _ _ _ _; exact ⟨fun _ => ⟨(), trivial, trivial⟩, fun _ => trivial⟩
  · intro s1 s2 _ _ hne; cases s1; cases s2; exact False.elim (hne rfl)
  · intro s1 s2 _ _ _ _ _; cases s1; cases s2; rfl
  · exact ⟨trivial, trivial, fun y hne => by cases y; exact False.elim (hne rfl)⟩

/-- E1P7 Repaired via H4 (PSR for Substances) + E1P6 Cor (zero reliance on Leibniz's E1P5!). -/
theorem e1p7_repaired (M : SpinozaModel) (hAx : StatedAxioms M) (h4 : H4_PSRSubstance M)
    {s : M.Entity} (hs : M.Substance s) :
    M.EssenceInvolvesExistence s ∧ M.Exists s ∧ M.SelfCaused s := by
  rcases h4.every_substance_has_cause s hs with ⟨c, hcs⟩
  have hceq : c = s := Classical.byContradiction fun hne =>
    e1p6_cor_direct_bypasses_leibniz M hAx hs hne hcs
  subst hceq
  have hess : M.EssenceInvolvesExistence c := h4.self_cause_involves_existence c hcs
  have hex : M.Exists c := h4.essence_existence_actual c hess
  have hnc : ¬ M.ConceivableAsNonExistent c := fun hcn => hAx.ax7 c hcn hess
  exact ⟨hess, hex, ⟨hess, hnc⟩⟩

-- ----------------------------------------------------------------------------
-- PROP. VIII: Every substance is necessarily infinite.
-- STATUS: GAP FOUND (Def II does not forbid a mode of the same nature from limiting a substance).
-- ----------------------------------------------------------------------------

/-- Countermodel #5: A 1-substance + 1-mode universe satisfying StatedAxioms + H1–H4,
    where the mode has `SameNature` and limits the substance — proving H5 is needed. -/
theorem e1p8_gap_countermodel :
    ∃ M : SpinozaModel,
      StatedAxioms M ∧
      H1_SharedAttrCommonality M ∧
      H2_IdentityOfIndiscernibles M ∧
      H3_AttrUniqueness M ∧
      H4_PSRSubstance M ∧
      ∃ s : M.Entity, M.Substance s ∧ M.FiniteAfterKind s := by
  -- false = substance, true = mode of false
  let M : SpinozaModel := {
    Entity := Bool
    Attr := Unit
    Exists := fun _ => True
    In := fun _ y => y = false
    ConceivedThrough := fun _ y => y = false
    Causes := fun x _ => x = false
    PreventsExistence := fun _ _ => False
    HasAttr := fun x _ => x = false
    InCommon := fun _ _ => True
    LimitedBy := fun x y => x = false ∧ y = true
    SameNature := fun _ _ => True
    EssenceInvolvesExistence := fun x => x = false
    ConceivableAsNonExistent := fun x => x = true
  }
  have hSubFalse : M.Substance false := ⟨rfl, rfl, fun y hne hy => hne hy⟩
  have hNotSubTrue : ¬ M.Substance true := fun h => by cases h.1
  refine ⟨M, ?_, ?_, ?_, ?_, ?_, false, hSubFalse, ⟨true, by decide, trivial, ⟨rfl, rfl⟩⟩⟩
  · exact {
      ax1 := fun x _ => by
        cases x
        · exact Or.inl rfl
        · exact Or.inr ⟨false, by decide, rfl⟩
      ax2 := fun x h => by
        cases x
        · rfl
        · exact False.elim (h ⟨false, by decide, rfl⟩)
      ax3 := fun _ _ _ => trivial
      ax4 := fun c _ hc => hc
      ax5 := fun _ _ h => False.elim (h trivial)
      ax7 := fun x hx hess => by cases x <;> cases hx <;> cases hess
    }
  · intro s1 s2 hs1 hs2
    cases s1
    · cases s2
      · exact ⟨fun _ => ⟨(), rfl, rfl⟩, fun _ => trivial⟩
      · exact False.elim (hNotSubTrue hs2)
    · exact False.elim (hNotSubTrue hs1)
  · intro s1 s2 hs1 hs2 hne
    cases s1
    · cases s2
      · exact False.elim (hne rfl)
      · exact False.elim (hNotSubTrue hs2)
    · exact False.elim (hNotSubTrue hs1)
  · intro s1 s2 _ hs1 hs2 _ _
    cases s1 <;> cases s2
    · rfl
    · exact False.elim (hNotSubTrue hs2)
    · exact False.elim (hNotSubTrue hs1)
    · rfl
  · exact {
      every_substance_has_cause := fun _ _ => ⟨false, rfl⟩
      self_cause_involves_existence := fun _ hcs => hcs
      essence_existence_actual := fun _ _ => trivial
    }

/-- E1P8 Repaired via H3 (E1P5) + H5 (Substance-Limit Closure). -/
theorem e1p8_repaired (M : SpinozaModel) (h3 : H3_AttrUniqueness M)
    (h5 : H5_SubstanceLimitClosure M) {s : M.Entity} (hs : M.Substance s) :
    ¬ M.FiniteAfterKind s := by
  rintro ⟨y, hne, hsame, hlim⟩
  rcases h5 s y hs hsame hlim with ⟨hySub, a, haS, haY⟩
  exact hne (h3 s y a hs hySub haS haY).symm

-- ----------------------------------------------------------------------------
-- PROP. IX & X: Multi-attribute substance is coherent (attribute multiplicity ≠ substance multiplicity).
-- ----------------------------------------------------------------------------

/-- E1P10 Consistency Witness: A single self-caused substance possessing TWO distinct attributes
    (Thought and Extension) satisfies StatedAxioms + H1–H5 simultaneously. -/
theorem e1p10_multi_attribute_substance_consistent :
    ∃ M : SpinozaModel,
      StatedAxioms M ∧ H1_SharedAttrCommonality M ∧ H2_IdentityOfIndiscernibles M ∧
      H3_AttrUniqueness M ∧ H4_PSRSubstance M ∧ H5_SubstanceLimitClosure M ∧
      ∃ (s : M.Entity) (a1 a2 : M.Attr),
        a1 ≠ a2 ∧ M.Substance s ∧ M.HasAttr s a1 ∧ M.HasAttr s a2 := by
  let M : SpinozaModel := {
    Entity := Unit
    Attr := Bool
    Exists := fun _ => True
    In := fun _ _ => True
    ConceivedThrough := fun _ _ => True
    Causes := fun _ _ => True
    PreventsExistence := fun _ _ => False
    HasAttr := fun _ _ => True
    InCommon := fun _ _ => True
    LimitedBy := fun _ _ => False
    SameNature := fun _ _ => True
    EssenceInvolvesExistence := fun _ => True
    ConceivableAsNonExistent := fun _ => False
  }
  refine ⟨M, ?_, ?_, ?_, ?_, ?_, ?_, (), false, true, by decide, ?_, trivial, trivial⟩
  · exact {
      ax1 := fun _ _ => Or.inl trivial
      ax2 := fun _ _ => trivial
      ax3 := fun _ _ _ => trivial
      ax4 := fun _ _ _ => trivial
      ax5 := fun _ _ h => False.elim (h trivial)
      ax7 := fun _ h => False.elim h
    }
  · intro _ _ _ _; exact ⟨fun _ => ⟨false, trivial, trivial⟩, fun _ => trivial⟩
  · intro s1 s2 _ _ hne; cases s1; cases s2; exact False.elim (hne rfl)
  · intro s1 s2 _ _ _ _ _; cases s1; cases s2; rfl
  · exact {
      every_substance_has_cause := fun _ _ => ⟨(), trivial⟩
      self_cause_involves_existence := fun _ _ => trivial
      essence_existence_actual := fun _ _ => trivial
    }
  · intro _ _ _ _ hlim; exact False.elim hlim
  · exact ⟨trivial, trivial, fun y hne => by cases y; exact False.elim (hne rfl)⟩

-- ----------------------------------------------------------------------------
-- PROP. XI: God necessarily exists.
-- STATUS: ONTOLOGICAL-ARGUMENT GAP FOUND (E1P1–E1P10 only prove conditional existence!).
-- ----------------------------------------------------------------------------

/-- What Spinoza's First Proof of E1P11 genuinely proves from E1P7 + Ax VII + Def VI:
    CONDITIONAL existence — IF anything satisfies `God`, THEN it necessarily exists. -/
theorem e1p11_first_proof_conditional_only (M : SpinozaModel) (hAx : StatedAxioms M)
    (h4 : H4_PSRSubstance M) {g : M.Entity} (hg : M.God g) :
    M.EssenceInvolvesExistence g ∧ M.Exists g ∧ ¬ M.ConceivableAsNonExistent g := by
  have h7 := e1p7_repaired M hAx h4 hg.1
  exact ⟨h7.1, h7.2.1, h7.2.2.2⟩

/-- Countermodel #6 (The Ontological-Argument Gap):
    A universe with 2 attributes `{Thought=false, Extension=true}` and 1 infinite, self-caused
    substance possessing ONLY `Thought` satisfies ALL StatedAxioms + H1 + H2 + H3 + H4 + H5 + H7 + H8
    (so E1P1 through E1P10 ALL HOLD!), yet NO God exists (`¬ ∃ g, M.God g`)! -/
theorem e1p11_no_god_countermodel :
    ∃ M : SpinozaModel,
      StatedAxioms M ∧ H1_SharedAttrCommonality M ∧ H2_IdentityOfIndiscernibles M ∧
      H3_AttrUniqueness M ∧ H4_PSRSubstance M ∧ H5_SubstanceLimitClosure M ∧
      H7_NoBareSubstance M ∧ H8_ExhaustiveOntology M ∧
      (¬ ∃ g, M.God g) := by
  let M : SpinozaModel := {
    Entity := Unit
    Attr := Bool
    Exists := fun _ => True
    In := fun _ _ => True
    ConceivedThrough := fun _ _ => True
    Causes := fun _ _ => True
    PreventsExistence := fun _ _ => False
    HasAttr := fun _ a => a = false
    InCommon := fun _ _ => True
    LimitedBy := fun _ _ => False
    SameNature := fun _ _ => True
    EssenceInvolvesExistence := fun _ => True
    ConceivableAsNonExistent := fun _ => False
  }
  refine ⟨M, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact {
      ax1 := fun _ _ => Or.inl trivial
      ax2 := fun _ _ => trivial
      ax3 := fun _ _ _ => trivial
      ax4 := fun _ _ _ => trivial
      ax5 := fun _ _ h => False.elim (h trivial)
      ax7 := fun _ h => False.elim h
    }
  · intro _ _ _ _; exact ⟨fun _ => ⟨false, rfl, rfl⟩, fun _ => trivial⟩
  · intro s1 s2 _ _ hne; cases s1; cases s2; exact False.elim (hne rfl)
  · intro s1 s2 _ _ _ _ _; cases s1; cases s2; rfl
  · exact {
      every_substance_has_cause := fun _ _ => ⟨(), trivial⟩
      self_cause_involves_existence := fun _ _ => trivial
      essence_existence_actual := fun _ _ => trivial
    }
  · intro _ _ _ _ hlim; exact False.elim hlim
  · intro _ _; exact ⟨false, rfl⟩
  · intro x _; exact Or.inl ⟨trivial, trivial, fun y hne => by cases y; exact False.elim (hne rfl)⟩
  · rintro ⟨g, _, hAll⟩
    have hT : true = false := hAll true
    cases hT

/-- E1P11 Repaired via Spinoza's Second Proof (H6: non-vacuous PSR for non-existence +
    consistency of God) combined with E1P6 Cor (no external cause can act on a substance). -/
theorem e1p11_repaired_via_second_proof (M : SpinozaModel) (hAx : StatedAxioms M)
    (h6 : H6_OntologicalPSR M) :
    ∃ g, M.God g ∧ M.Exists g := by
  apply h6.god_exists_unless_externally_prevented
  intro s y hs hne hprev
  exact e1p6_cor_direct_bypasses_leibniz M hAx hs hne (h6.prevention_is_causal y s hs hprev)

-- ----------------------------------------------------------------------------
-- PROP. XII & XIII: No substance (and in particular no absolutely infinite substance) is divisible.
-- STATUS: VERIFIED DIRECTLY FROM E1P5 (H3) + E1P7 (H4).
-- ----------------------------------------------------------------------------

/-- Formalization of Spinoza's two-case division hypothesis in E1P12–E1P13:
    Either division yields two distinct parts retaining substancehood of the same attribute,
    or the substance ceases to exist. -/
def DivisibleSubstance (M : SpinozaModel) (s : M.Entity) : Prop :=
  (∃ p1 p2 a, p1 ≠ p2 ∧ M.Substance p1 ∧ M.Substance p2 ∧ M.HasAttr p1 a ∧ M.HasAttr p2 a)
  ∨ ¬ M.Exists s

theorem e1p12_e1p13_substance_indivisible (M : SpinozaModel) (hAx : StatedAxioms M)
    (h3 : H3_AttrUniqueness M) (h4 : H4_PSRSubstance M)
    {s : M.Entity} (hs : M.Substance s) :
    ¬ DivisibleSubstance M s := by
  rintro (⟨p1, p2, a, hne, hp1, hp2, ha1, ha2⟩ | hnotex)
  · exact hne (h3 p1 p2 a hp1 hp2 ha1 ha2)
  · exact hnotex (e1p7_repaired M hAx h4 hs).2.1

theorem e1p13_god_indivisible (M : SpinozaModel) (hAx : StatedAxioms M)
    (h3 : H3_AttrUniqueness M) (h4 : H4_PSRSubstance M)
    {g : M.Entity} (hg : M.God g) :
    ¬ DivisibleSubstance M g :=
  e1p12_e1p13_substance_indivisible M hAx h3 h4 hg.1

-- ----------------------------------------------------------------------------
-- PROP. XIV: Besides God no substance can be granted or conceived (MONISM!).
-- STATUS: SURPRISE DISCOVERY — Ax V + Def III + H1 ALREADY PROVE "No Bare Substance" (H7)!
--         Without H1 (or H7), a bare attribute-less substance CAN coexist alongside God!
-- ----------------------------------------------------------------------------

/-- SURPRISE KERNEL DISCOVERY:
    Under StatedAxioms (Def III + Ax V) + H1 (Shared-Attribute Commonality), NO bare attribute-less
    substance can exist! Because a substance is conceived through itself (Def III), it must have
    something in common with itself (Ax V), hence it must possess at least one attribute (H1)! -/
theorem h7_derived_from_ax5_and_h1 (M : SpinozaModel) (hAx : StatedAxioms M)
    (h1 : H1_SharedAttrCommonality M) :
    H7_NoBareSubstance M := by
  intro s hs
  have hcomm : M.InCommon s s := Classical.byContradiction fun hno =>
    (hAx.ax5 s s hno).1 hs.2.1
  rcases (h1 s s hs hs).mp hcomm with ⟨a, ha, _⟩
  exact ⟨a, ha⟩

/-- Countermodel #7 (Bare-Substance Gap when H1 & H7 are omitted):
    Without H1 (or H7), a 2-substance universe `{God=false, Bare=true}` satisfies StatedAxioms +
    H2 + H3 (E1P5) + H4 (E1P7) + H5 (E1P8) AND God exists (E1P11), yet Monism FAILS because
    a bare attribute-less substance coexists alongside God! -/
theorem e1p14_bare_substance_countermodel_without_h1 :
    ∃ M : SpinozaModel,
      StatedAxioms M ∧ H2_IdentityOfIndiscernibles M ∧
      H3_AttrUniqueness M ∧ H4_PSRSubstance M ∧ H5_SubstanceLimitClosure M ∧
      ∃ g s : M.Entity, M.God g ∧ M.Exists g ∧ M.Substance s ∧ s ≠ g := by
  let M : SpinozaModel := {
    Entity := Bool
    Attr := Unit
    Exists := fun _ => True
    In := fun x y => x = y
    ConceivedThrough := fun x y => x = y
    Causes := fun x y => x = y
    PreventsExistence := fun _ _ => False
    HasAttr := fun x _ => x = false
    InCommon := fun x y => x = y
    LimitedBy := fun _ _ => False
    SameNature := fun x y => x = y
    EssenceInvolvesExistence := fun _ => True
    ConceivableAsNonExistent := fun _ => False
  }
  refine ⟨M, ?_, ?_, ?_, ?_, ?_, false, true, ?_, trivial, ?_, by decide⟩
  · exact {
      ax1 := fun _ _ => Or.inl rfl
      ax2 := fun _ _ => rfl
      ax3 := fun _ _ _ => trivial
      ax4 := fun _ _ h => h.symm
      ax5 := fun _ _ hno => ⟨fun h => hno h, fun h => hno h.symm⟩
      ax7 := fun _ h => False.elim h
    }
  · intro s1 s2 _ _ hne
    left
    refine ⟨(), ?_⟩
    cases s1 <;> cases s2
    · exact False.elim (hne rfl)
    · intro h; have hF : M.HasAttr false () := rfl; rw [h] at hF; cases hF
    · intro h; have hF : M.HasAttr false () := rfl; rw [← h] at hF; cases hF
    · exact False.elim (hne rfl)
  · intro s1 s2 _ _ _ ha1 ha2
    rw [ha1, ha2]
  · exact {
      every_substance_has_cause := fun s _ => ⟨s, rfl⟩
      self_cause_involves_existence := fun _ _ => trivial
      essence_existence_actual := fun _ _ => trivial
    }
  · intro _ _ _ _ hlim; exact False.elim hlim
  · exact ⟨⟨rfl, rfl, fun y hne hy => hne hy.symm⟩, fun _ => rfl⟩
  · exact ⟨rfl, rfl, fun y hne hy => hne hy.symm⟩

/-- E1P14 — SUBSTANCE MONISM PROVED IN LEAN 4'S PURE KERNEL:
    From StatedAxioms + H1 (which derives H7 automatically!) + H3 (E1P5) + H6 (E1P11),
    God exists and NO other substance can exist! -/
theorem e1p14_monism (M : SpinozaModel) (hAx : StatedAxioms M)
    (h1 : H1_SharedAttrCommonality M) (h3 : H3_AttrUniqueness M) (h6 : H6_OntologicalPSR M) :
    ∃ g, M.God g ∧ M.Exists g ∧ ∀ s, M.Substance s → s = g := by
  rcases e1p11_repaired_via_second_proof M hAx h6 with ⟨g, hg, hgEx⟩
  refine ⟨g, hg, hgEx, ?_⟩
  intro s hs
  rcases h7_derived_from_ax5_and_h1 M hAx h1 s hs with ⟨a, haS⟩
  exact h3 s g a hs hg.1 haS (hg.2 a)

-- ----------------------------------------------------------------------------
-- PROP. XV: Whatsoever is, is in God, and without God nothing can be, or be conceived.
-- STATUS: VERIFIED DIRECTLY FROM E1P14 + H8 (Exhaustive Substance/Mode Ontology)!
-- ----------------------------------------------------------------------------

theorem e1p15_everything_in_god (M : SpinozaModel) (hAx : StatedAxioms M)
    (h1 : H1_SharedAttrCommonality M) (h3 : H3_AttrUniqueness M)
    (h6 : H6_OntologicalPSR M) (h8 : H8_ExhaustiveOntology M) :
    ∃ g, M.God g ∧ M.Exists g ∧ ∀ x, M.Exists x → M.In x g ∧ M.ConceivedThrough x g := by
  rcases e1p14_monism M hAx h1 h3 h6 with ⟨g, hg, hgEx, hUnique⟩
  refine ⟨g, hg, hgEx, ?_⟩
  intro x hxEx
  rcases h8 x hxEx with hSub | ⟨s, _, hsSub, hin, hconc⟩
  · have hxg : x = g := hUnique x hSub
    subst hxg
    exact ⟨hg.1.1, hg.1.2.1⟩
  · have hsg : s = g := hUnique s hsSub
    subst hsg
    exact ⟨hin, hconc⟩

-- ============================================================================
-- 5. Global Consistency (Non-Vacuity) Proof for the Complete Repaired System
-- ============================================================================

/-- Concrete 2-entity (`God = false`, `FiniteMode = true`), 2-attribute (`Thought = false`,
    `Extension = true`) model satisfying ALL StatedAxioms AND ALL Hidden Premises (H1–H8)
    simultaneously — mathematically proving our repaired Spinoza Part I system is 100% CONSISTENT
    (not vacuously `False`). Scope note on E1D6: while this witness uses finite `Attr := Bool`
    for compactness, the identical model lifts verbatim to any infinite `Attr` (e.g., `Nat`)
    because `HasAttr := fun x _ => x = false` holds for every attribute. -/
theorem full_part1_repaired_system_consistent :
    ∃ M : SpinozaModel,
      StatedAxioms M ∧
      H1_SharedAttrCommonality M ∧
      H2_IdentityOfIndiscernibles M ∧
      H3_AttrUniqueness M ∧
      H4_PSRSubstance M ∧
      H5_SubstanceLimitClosure M ∧
      H6_OntologicalPSR M ∧
      H7_NoBareSubstance M ∧
      H8_ExhaustiveOntology M ∧
      (∃ g m, M.God g ∧ M.ModeOf m g ∧ M.Free g ∧ M.Eternal g) := by
  -- false = God (Substance with Thought & Extension); true = Finite Mode in God
  let M : SpinozaModel := {
    Entity := Bool
    Attr := Bool
    Exists := fun _ => True
    In := fun _ y => y = false
    ConceivedThrough := fun _ y => y = false
    Causes := fun x _ => x = false
    PreventsExistence := fun _ _ => False
    HasAttr := fun x _ => x = false
    InCommon := fun _ _ => True
    LimitedBy := fun _ _ => False
    SameNature := fun _ _ => True
    EssenceInvolvesExistence := fun x => x = false
    ConceivableAsNonExistent := fun x => x = true
  }
  have hSubFalse : M.Substance false :=
    ⟨rfl, rfl, fun y hne hy => hne hy⟩
  have hNotSubTrue : ¬ M.Substance true := by
    intro h; cases h.1
  refine ⟨M, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, false, true, ?_, ?_, ?_, rfl⟩
  · exact {
      ax1 := fun x _ => by
        cases x
        · exact Or.inl rfl
        · exact Or.inr ⟨false, by decide, rfl⟩
      ax2 := fun x h => by
        cases x
        · rfl
        · exact False.elim (h ⟨false, by decide, rfl⟩)
      ax3 := fun _ _ _ => trivial
      ax4 := fun _ _ hc => hc
      ax5 := fun _ _ h => False.elim (h trivial)
      ax7 := fun x hx hess => by cases x <;> cases hx <;> cases hess
    }
  · intro s1 s2 hs1 hs2
    cases s1
    · cases s2
      · exact ⟨fun _ => ⟨false, rfl, rfl⟩, fun _ => trivial⟩
      · exact False.elim (hNotSubTrue hs2)
    · exact False.elim (hNotSubTrue hs1)
  · intro s1 s2 hs1 hs2 hne
    cases s1
    · cases s2
      · exact False.elim (hne rfl)
      · exact False.elim (hNotSubTrue hs2)
    · exact False.elim (hNotSubTrue hs1)
  · intro s1 s2 _ hs1 hs2 _ _
    cases s1
    · cases s2
      · rfl
      · exact False.elim (hNotSubTrue hs2)
    · exact False.elim (hNotSubTrue hs1)
  · exact {
      every_substance_has_cause := fun s _ => ⟨false, rfl⟩
      self_cause_involves_existence := fun s hcs => hcs
      essence_existence_actual := fun _ _ => trivial
    }
  · intro _ _ _ _ hlim; exact False.elim hlim
  · exact {
      prevention_is_causal := fun _ _ _ h => False.elim h
      god_exists_unless_externally_prevented := fun _ =>
        ⟨false, ⟨hSubFalse, fun _ => rfl⟩, trivial⟩
    }
  · intro s hs
    cases s
    · exact ⟨false, rfl⟩
    · exact False.elim (hNotSubTrue hs)
  · intro x _
    cases x
    · exact Or.inl hSubFalse
    · exact Or.inr ⟨false, by decide, hSubFalse, rfl, rfl⟩
  · exact ⟨hSubFalse, fun _ => rfl⟩
  · exact ⟨by decide, hSubFalse, rfl, rfl⟩
  · exact ⟨⟨rfl, by decide⟩, fun y hy => hy⟩

end SpinozaEthics.Part1Foundations
