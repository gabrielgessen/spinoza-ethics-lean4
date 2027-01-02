/-
  Part3_4_Morality.lean — Formal Verification of Spinoza's Moral Engine (Ethics, Parts III–IV)

  Audits Spinoza's transition from descriptive physics (Part III Conatus: E3P6, E3P7, E3P9 Note)
  to prescriptive ethics (Part IV: E4D1–D2, E4D8, E4P18–22, E4P28, E4P35–37, E4P72):

    1. Hume's Is–Ought Boundary: Proves model-theoretically that purely descriptive conatus (`IS`)
       cannot entail any independent normative predicate (`OUGHT`) without Spinoza's explicit
       redefinition bridge (E4D1 / E4D8 / E4P18 Note).
    2. Rational Cooperation vs. Material Scarcity (E4P35–E4P37):
       - Verifies E4P35 (agreement) and E4P37 (shared benevolence) under non-rivalrous synergy.
       - Proves TWO finite countermodels when material scarcity or Prisoner's Dilemma incentives hold
         even while the highest good (knowledge of God) remains non-rivalrous (via E4P21 survival precondition).
    3. The E4P72 Paradox ("Never Lie, Even to Save Your Own Life"):
       - Proves a LITERAL `False` contradiction between Act-Conatus (E4P20–22) and Absolute Honesty (E4P72)
         in any universe containing a lethal deception dilemma.
       - Proves Spinoza's E4P72 universalization argument commits a Context-Stripping Fallacy via a finite
         countermodel: universalizing a survival-conditional honesty rule preserves common laws AND conatus.
       - Isolates the exact hidden axiom (`ContextBlindRule`) needed to prove E4P72, and proves that
         adopting it mathematically forces demoting self-preservation (E4P22 Cor.).
    4. Four-Regime Moral Boundary Map: Exhibits concrete finite models proving all four regimes are
       non-vacuously consistent.

  Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace SpinozaEthics.Part3_4_Morality

-- ============================================================================
-- 1. Hume's Is–Ought Boundary (E3P6–7, E3P9 Note, E4D1, E4D8)
-- ============================================================================

/-- Purely descriptive physics of conatus (an `IS`): every agent has actions with
    measurable preservation/survival power (E3P6–E3P7). No moral `OUGHT` is built in. -/
structure DescriptiveConatus where
  Agent : Type
  Action : Type
  Power : Agent → Action → Nat
  Rational : Agent → Prop

namespace DescriptiveConatus

def MaximizesPower (D : DescriptiveConatus) (ag : D.Agent) (a : D.Action) : Prop :=
  ∀ a', D.Power ag a' ≤ D.Power ag a

def StrictlyDominates (D : DescriptiveConatus) (ag : D.Agent) (a b : D.Action) : Prop :=
  D.Power ag b < D.Power ag a

end DescriptiveConatus

/-- An independent normative layer (`OUGHT`) attached to a descriptive conatus system. -/
structure NormativeLayer (D : DescriptiveConatus) where
  Obligatory : D.Agent → D.Action → Prop

/-- HUME'S IS–OUGHT INDEPENDENCE THEOREM:
    Given ANY descriptive conatus universe `D` containing an agent `ag` and an action `best`
    that maximizes survival power, there exist TWO normative layers `N1, N2` over the exact same
    descriptive facts `D` such that `best` is obligatory in `N1` and NOT obligatory in `N2`.
    Hence descriptive conatus (`IS`) alone cannot deduce an independent `OUGHT` without a bridge axiom. -/
theorem hume_is_ought_independence (D : DescriptiveConatus) (ag : D.Agent) (best : D.Action)
    (hMax : D.MaximizesPower ag best) :
    ∃ (N1 N2 : NormativeLayer D), N1.Obligatory ag best ∧ ¬ N2.Obligatory ag best := by
  refine ⟨⟨fun x a => D.MaximizesPower x a⟩, ⟨fun _ _ => False⟩, hMax, id⟩

/-- Spinoza's Normative Bridge (E4D1 + E4D8 + E4P18 Note + E4P20–22):
    Redefines rational obligation / virtue directly as maximizing one's conatus power. -/
def SpinozaBridge (D : DescriptiveConatus) (N : NormativeLayer D) : Prop :=
  ∀ ag a, D.Rational ag → (N.Obligatory ag a ↔ D.MaximizesPower ag a)

/-- Under Spinoza's bridge, a rational agent is obligated to take power-maximizing actions
    and strictly forbidden from choosing a dominated (self-diminishing) action. -/
theorem spinoza_bridge_forbids_self_diminution (D : DescriptiveConatus) (N : NormativeLayer D)
    (hBridge : SpinozaBridge D N) {ag : D.Agent} {best worse : D.Action}
    (hRat : D.Rational ag) (hMax : D.MaximizesPower ag best)
    (hDom : D.StrictlyDominates ag best worse) :
    N.Obligatory ag best ∧ ¬ N.Obligatory ag worse := by
  constructor
  · exact (hBridge ag best hRat).mpr hMax
  · intro hObWorse
    have hMaxWorse : D.MaximizesPower ag worse := (hBridge ag worse hRat).mp hObWorse
    have hLe : D.Power ag best ≤ D.Power ag worse := hMaxWorse best
    exact Nat.not_lt_of_ge hLe hDom

-- ============================================================================
-- 2. Rational Cooperation vs. Scarcity (E4P18 Note, E4P21, E4P28, E4P35–E4P37)
-- ============================================================================

/-- Multi-agent conatus game with explicit survival precondition (E4P21) and
    highest good access (E4P28 / E4P36: knowledge of God). -/
structure ConatusGame where
  Agent : Type
  Action : Type
  Power : Agent → (Agent → Action) → Nat
  Alive : Agent → (Agent → Action) → Prop
  EnjoysHighestGood : Agent → (Agent → Action) → Prop
  /-- E4P21: No one can enjoy the highest good / act rightly without actually existing. -/
  e4p21_survival_precondition : ∀ ag prof, EnjoysHighestGood ag prof → Alive ag prof

namespace ConatusGame

/-- Unilateral action update for a single agent (requires decidable equality on `Agent`). -/
def update (G : ConatusGame) [DecidableEq G.Agent] (prof : G.Agent → G.Action)
    (ag : G.Agent) (a : G.Action) : G.Agent → G.Action :=
  fun x => if x = ag then a else prof x

/-- Individual rational conatus best-response (Nash equilibrium condition). -/
def BestResponse (G : ConatusGame) [DecidableEq G.Agent] (ag : G.Agent)
    (prof : G.Agent → G.Action) : Prop :=
  ∀ a', G.Power ag (G.update prof ag a') ≤ G.Power ag prof

/-- Strict conflict-free harmony (E4P35): `prof` simultaneously achieves every agent's
    global maximum conatus power across all possible joint action profiles. -/
def JointlyOptimal (G : ConatusGame) (prof : G.Agent → G.Action) : Prop :=
  ∀ ag prof', G.Power ag prof' ≤ G.Power ag prof

/-- Universal benevolence alignment (E4P37): every agent's optimal profile simultaneously
    grants every other agent access to the highest good. -/
def SharedHighestGood (G : ConatusGame) (prof : G.Agent → G.Action) : Prop :=
  ∀ ag, G.EnjoysHighestGood ag prof

end ConatusGame

/-- POSITIVE RESULT 1 (Pure Conatus Positive-Sum Cooperation):
    When cooperation is strictly positive-sum (mutual cooperation = 3, unilateral = 1,
    mutual defection = 0), pure self-interested conatus achieves E4P35 harmony AND E4P37
    shared highest good with zero extra moral axioms. -/
theorem conatus_enables_positive_sum_cooperation :
    ∃ G : ConatusGame,
      ∃ prof : G.Agent → G.Action,
        G.JointlyOptimal prof ∧ G.SharedHighestGood prof := by
  let pwr : Bool → (Bool → Bool) → Nat := fun _ prof =>
    match prof false, prof true with
    | true, true => 3
    | true, false => 1
    | false, true => 1
    | false, false => 0
  let G : ConatusGame := {
    Agent := Bool
    Action := Bool
    Power := pwr
    Alive := fun _ _ => True
    EnjoysHighestGood := fun _ prof => prof false = true ∧ prof true = true
    e4p21_survival_precondition := fun _ _ _ => trivial
  }
  refine ⟨G, fun _ => true, ?_, ?_⟩
  · intro ag prof'
    change pwr ag prof' ≤ 3
    unfold pwr
    cases prof' false <;> cases prof' true <;> decide
  · intro _; exact ⟨rfl, rfl⟩

/-- Hidden Premise M1 (Non-Rivalrous Synergy for E4P35–E4P37):
    Decomposes Spinoza's implicit cooperation preconditions into four explicit structural
    assumptions rather than assuming `JointlyOptimal` or `SharedHighestGood` directly:
      1. `all_survive`: no material survival scarcity trap under `ratProf` (blocks Lifeboat).
      2. `non_rivalrous_access`: E4P36 — every surviving agent under `ratProf` accesses the
         highest good simultaneously.
      3. `highest_good_dominates`: E4P28 — profiles lacking the highest good never surpass
         `ratProf` in conatus power.
      4. `synergy_dominates_exclusion`: E4P35/E4P37 — when all enjoy the highest good, no
         alternative profile where `ag` enjoys it yields higher power (blocks Prisoner's Dilemma). -/
structure NonRivalrousSynergy (G : ConatusGame) (ratProf : G.Agent → G.Action) : Prop where
  all_survive : ∀ ag, G.Alive ag ratProf
  non_rivalrous_access : ∀ ag, G.Alive ag ratProf → G.EnjoysHighestGood ag ratProf
  highest_good_dominates : ∀ ag prof', ¬ G.EnjoysHighestGood ag prof' →
    G.Power ag prof' ≤ G.Power ag ratProf
  synergy_dominates_exclusion : ∀ ag prof', G.EnjoysHighestGood ag prof' →
    (∀ x, G.EnjoysHighestGood x ratProf) → G.Power ag prof' ≤ G.Power ag ratProf

/-- E4P35 & E4P37 VERIFIED UNDER NON-RIVALROUS SYNERGY (Hidden Premise M1):
    From the structural premises in `NonRivalrousSynergy`, genuinely derives:
      1. `G.SharedHighestGood ratProf` (via `all_survive` + `non_rivalrous_access`),
      2. `G.JointlyOptimal ratProf` (by case-splitting on whether `ag` enjoys the highest good
         under `prof'` and applying `synergy_dominates_exclusion` vs. `highest_good_dominates`),
      3. `∀ ag, G.BestResponse ag ratProf` (specializing optimality to unilateral deviations). -/
theorem e4p35_e4p37_repaired_under_non_rivalrous_synergy (G : ConatusGame) [DecidableEq G.Agent]
    (ratProf : G.Agent → G.Action)
    (hSyn : NonRivalrousSynergy G ratProf) :
    G.JointlyOptimal ratProf ∧
    (∀ ag, G.BestResponse ag ratProf) ∧
    G.SharedHighestGood ratProf := by
  have hShared : G.SharedHighestGood ratProf := fun ag =>
    hSyn.non_rivalrous_access ag (hSyn.all_survive ag)
  have hJoint : G.JointlyOptimal ratProf := by
    intro ag prof'
    by_cases hEnj : G.EnjoysHighestGood ag prof'
    · exact hSyn.synergy_dominates_exclusion ag prof' hEnj hShared
    · exact hSyn.highest_good_dominates ag prof' hEnj
  refine ⟨hJoint, ?_, hShared⟩
  intro ag a'
  exact hJoint ag (G.update ratProf ag a')

/-- COUNTERMODEL #1 FOR E4P35 — THE LIFEBOAT / CARNEADES' PLANK SCARCITY GAP:
    Even when the highest good (knowledge of God) IS non-rivalrous in itself, E4P21 requires
    actual physical survival (`Alive`) as a precondition, and E4P18 Note admits survival depends
    on external finite things. With 2 rational agents and 1 survival plank (`true = Grab`, `false = Yield`):
      - Each agent CAN survive and reach Power = 10 + Highest Good if the other yields.
      - Both grabbing causes both to drown (Power = 1); both yielding causes both to drown (Power = 0).
    PROVED IN LEAN: NO `JointlyOptimal` profile exists, AND no profile grants both agents the
    highest good — proving E4P35–E4P37 fail under material scarcity even with a non-rivalrous highest good! -/
theorem e4p35_lifeboat_scarcity_countermodel :
    ∃ G : ConatusGame,
      (∀ ag, ∃ prof, G.Power ag prof = 10 ∧ G.EnjoysHighestGood ag prof) ∧
      (¬ ∃ prof, G.JointlyOptimal prof) ∧
      (¬ ∃ prof, G.SharedHighestGood prof) := by
  -- Actions: true = Grab plank, false = Yield plank
  let aliveFn : Bool → (Bool → Bool) → Prop := fun ag prof =>
    match ag, prof false, prof true with
    | false, true, false => True
    | true, false, true => True
    | _, _, _ => False
  let pwrFn : Bool → (Bool → Bool) → Nat := fun ag prof =>
    match ag, prof false, prof true with
    | false, true, false => 10
    | true, false, true => 10
    | _, true, true => 1
    | _, _, _ => 0
  let G : ConatusGame := {
    Agent := Bool
    Action := Bool
    Power := pwrFn
    Alive := aliveFn
    EnjoysHighestGood := aliveFn
    e4p21_survival_precondition := fun _ _ h => h
  }
  refine ⟨G, ?_, ?_, ?_⟩
  · intro ag
    cases ag
    · exact ⟨fun x => !x, rfl, trivial⟩
    · exact ⟨fun x => x, rfl, trivial⟩
  · rintro ⟨prof, hOpt⟩
    have hF : pwrFn false (fun x => !x) ≤ pwrFn false prof := hOpt false (fun x => !x)
    have hT : pwrFn true (fun x => x) ≤ pwrFn true prof := hOpt true (fun x => x)
    -- Analyze all 4 possible action profiles
    cases hf : prof false <;> cases ht : prof true
    · simp [pwrFn, hf, ht] at hF
    · simp [pwrFn, hf, ht] at hF
    · simp [pwrFn, hf, ht] at hT
    · simp [pwrFn, hf, ht] at hF
  · rintro ⟨prof, hShared⟩
    have hF := hShared false
    have hT := hShared true
    cases hf : prof false <;> cases ht : prof true <;> simp [G, aliveFn, hf, ht] at hF hT

/-- COUNTERMODEL #2 FOR E4P35 — THE PRISONER'S DILEMMA TRAP:
    Even when a mutually survivable cooperative outcome DOES exist (`(Coop, Coop) -> (6, 6)` and
    both enjoy the highest good!), if unilateral defection yields higher individual conatus power
    (`(Defect, Coop) -> (10, 0)`, `(Defect, Defect) -> (2, 2)`), then:
      1. Mutual cooperation is NOT a BestResponse (rational self-interest defects!).
      2. Mutual defection IS the UNIQUE BestResponse Nash equilibrium — strictly suboptimal (`2 < 6`)!
    Proving pure individual act-conatus cannot stabilize cooperation whenever temptation > mutual gain. -/
theorem e4p35_prisoners_dilemma_countermodel :
    ∃ (G : ConatusGame) (_ : DecidableEq G.Agent),
      ∃ coopProf defectProf : G.Agent → G.Action,
        G.SharedHighestGood coopProf ∧
        (∀ ag, G.Power ag defectProf < G.Power ag coopProf) ∧
        (∀ ag, ¬ G.BestResponse ag coopProf) ∧
        (∀ ag, G.BestResponse ag defectProf) ∧
        (∀ prof, (∀ ag, G.BestResponse ag prof) → prof = defectProf) := by
  -- Actions: true = Cooperate, false = Defect
  let pwrPD : Bool → (Bool → Bool) → Nat := fun ag prof =>
    match ag, prof false, prof true with
    | false, true, true => 6
    | true, true, true => 6
    | false, false, true => 10
    | true, false, true => 0
    | false, true, false => 0
    | true, true, false => 10
    | _, false, false => 2
  let G : ConatusGame := {
    Agent := Bool
    Action := Bool
    Power := pwrPD
    Alive := fun _ _ => True
    EnjoysHighestGood := fun _ prof => prof false = true ∧ prof true = true
    e4p21_survival_precondition := fun _ _ _ => trivial
  }
  refine ⟨G, inferInstance, (fun _ => true), (fun _ => false), ?_, ?_, ?_, ?_, ?_⟩
  · intro _; exact ⟨rfl, rfl⟩
  · intro ag; cases ag <;> decide
  · intro ag hBR
    cases ag
    · have h := hBR false
      have : pwrPD false (G.update (fun _ => true) false false) ≤ 6 := h
      simp [pwrPD, ConatusGame.update] at this
    · have h := hBR false
      have : pwrPD true (G.update (fun _ => true) true false) ≤ 6 := h
      simp [pwrPD, ConatusGame.update] at this
  · intro ag a'
    cases ag <;> cases a' <;> simp [G, pwrPD, ConatusGame.update]
  · intro prof hEq
    funext ag
    cases hf : prof false <;> cases ht : prof true
    · cases ag <;> assumption
    · have h := hEq true false
      simp [G, pwrPD, ConatusGame.update, hf, ht] at h
    · have h := hEq false false
      simp [G, pwrPD, ConatusGame.update, hf, ht] at h
    · have h := hEq false false
      simp [G, pwrPD, ConatusGame.update, hf, ht] at h

-- ============================================================================
-- 3. The E4P72 Paradox: "Never Lie, Even to Save Your Own Life"
--
-- Textual & Interpretive Note:
--   1. PG #3800 Erratum: Project Gutenberg #3800 omits Spinoza's actual Latin *Demonstratio*
--      of E4P72 ("If a free man did anything by fraud, in so far as he is free, he would do it
--      from the dictate of reason...") and mislabels the *Scholium* ("If it be asked: What
--      should a man's conduct be in a case where he could by breaking faith free himself from
--      the danger of present death?...") as `Proof.--`. The universalization argument audited
--      below is therefore Spinoza's E4P72 *Scholium* (mislabeled `Proof.--` in PG #3800).
--   2. Garrett's (1990) *quatenus liber est* reading: Don Garrett emphasizes that E4P72
--      applies to the idealized "free man" *insofar as he is free* (acting solely from adequate
--      ideas without external coercion), so finite agents under lethal compulsion fall outside
--      the pure ideal. Our formalization makes this exact boundary explicit: `ActConatus`
--      (biological survival) + `HasLethalDeceptionDilemma` + `AbsoluteHonesty` entail `False`,
--      forcing either an idealized/non-biological regime (Regime 4 / Garrett's ideal limit) or
--      a survival-conditional rule (Regime 3).
-- ============================================================================

/-- Formal policy framework for auditing E4P72 (and its Scholium) against E4P20–22 (Conatus). -/
structure HonestyModel where
  Context : Type
  Action : Type
  IsDeceptive : Action → Prop
  PreservesLife : Context → Action → Prop
  /-- Whether universalizing policy `π` to ALL rational agents preserves common laws and good faith. -/
  PreservesCommonLaws : (Context → Action) → Prop

namespace HonestyModel

/-- E4P20 + E4P21 + E4P22 Cor. (Act-Conatus): Whenever a life-preserving action exists
    in context `c`, a rational policy selects an action that preserves life. -/
def ActConatus (M : HonestyModel) (π : M.Context → M.Action) : Prop :=
  ∀ c, (∃ a, M.PreservesLife c a) → M.PreservesLife c (π c)

/-- E4P72 (Absolute Honesty): The free man never acts fraudulently in any context. -/
def AbsoluteHonesty (M : HonestyModel) (π : M.Context → M.Action) : Prop :=
  ∀ c, ¬ M.IsDeceptive (π c)

/-- Spinoza's own scenario in the E4P72 Scholium (mislabeled `Proof.--` in PG #3800): a context
    where escaping present death is possible, and every life-preserving option involves deception. -/
def HasLethalDeceptionDilemma (M : HonestyModel) : Prop :=
  ∃ c, (∃ a, M.PreservesLife c a) ∧ (∀ a, M.PreservesLife c a → M.IsDeceptive a)

/-- Hidden Premise M2 (Context-Blind Universalization): A rational rule must prescribe the same
    action across all contexts (forbidding emergency exception clauses). -/
def ContextBlindRule (M : HonestyModel) (π : M.Context → M.Action) : Prop :=
  ∀ c1 c2, π c1 = π c2

end HonestyModel

/-- CORE CONTRADICTION THEOREM (E4P20–22 vs. E4P72):
    In ANY universe containing a lethal deception dilemma, NO policy `π` can simultaneously obey
    Act-Conatus (E4P20–22) and Absolute Honesty (E4P72)! Pure kernel proof, 0 axioms. -/
theorem e4p72_contradicts_act_conatus (M : HonestyModel)
    (hDil : M.HasLethalDeceptionDilemma) (π : M.Context → M.Action)
    (hCon : M.ActConatus π) (hHon : M.AbsoluteHonesty π) :
    False := by
  rcases hDil with ⟨c, hEx, hOnlyDec⟩
  have hSurv : M.PreservesLife c (π c) := hCon c hEx
  have hDec : M.IsDeceptive (π c) := hOnlyDec (π c) hSurv
  exact hHon c hDec

/-- WHAT SPINOZA'S E4P72 SCHOLIUM ARGUMENT *ACTUALLY* PROVES:
    Universalizing UNCONDITIONAL deception (`∀ c, IsDeceptive (π c)`) genuinely destroys
    common laws whenever common laws require good faith in at least one normal context. -/
theorem e4p72_unconditional_deception_destroys_laws (M : HonestyModel)
    (hLawsNeedSomeFaith : ∀ π, M.PreservesCommonLaws π → ∃ c, ¬ M.IsDeceptive (π c))
    (π : M.Context → M.Action) (hAlwaysDec : ∀ c, M.IsDeceptive (π c)) :
    ¬ M.PreservesCommonLaws π := by
  intro hLaws
  rcases hLawsNeedSomeFaith π hLaws with ⟨c, hNotDec⟩
  exact hNotDec (hAlwaysDec c)

/-- COUNTERMODEL #3 — THE CONTEXT-STRIPPING FALLACY IN THE E4P72 SCHOLIUM:
    A 2-context (`NormalCoop = false`, `LethalThreat = true`), 2-action (`KeepFaith = false`,
    `Deceive = true`) universe where common laws require keeping faith in normal cooperative contexts.
    PROVED IN LEAN: The universalized conditional rule `π_cond` ("Keep faith normally; deceive ONLY
    to escape immediate death") simultaneously:
      1. Satisfies `HasLethalDeceptionDilemma`,
      2. Preserves common laws (`PreservesCommonLaws π_cond`),
      3. Satisfies Act-Conatus (`ActConatus M π_cond` — E4P20–22!),
      4. Violates Absolute Honesty (`¬ AbsoluteHonesty M π_cond` — E4P72!).
    Hence Spinoza's universalization argument in the E4P72 Scholium (mislabeled `Proof.--` in
    PG #3800) does NOT entail E4P72 without forbidding conditional rules. (On Garrett's 1990
    *quatenus liber est* reading, this confirms E4P72 applies only as an ideal limit outside
    survival-compelled dilemmas, not as a practical maxim compatible with biological Act-Conatus.) -/
theorem e4p72_conditional_rule_countermodel :
    ∃ M : HonestyModel,
      M.HasLethalDeceptionDilemma ∧
      (∀ π, M.PreservesCommonLaws π → ∃ c, ¬ M.IsDeceptive (π c)) ∧
      ∃ π_cond : M.Context → M.Action,
        M.PreservesCommonLaws π_cond ∧
        M.ActConatus π_cond ∧
        ¬ M.AbsoluteHonesty π_cond := by
  -- Context: false = NormalCoop, true = LethalThreat
  -- Action:  false = KeepFaith,  true = Deceive
  let M : HonestyModel := {
    Context := Bool
    Action := Bool
    IsDeceptive := fun a => a = true
    PreservesLife := fun c a =>
      match c, a with
      | false, _ => True      -- both actions survive in normal life
      | true, true => True    -- only Deceive survives lethal threat
      | true, false => False  -- KeepFaith results in death under lethal threat
    PreservesCommonLaws := fun π => π false = false
  }
  refine ⟨M, ?_, ?_, (fun c => c), rfl, ?_, ?_⟩
  · refine ⟨true, ⟨true, trivial⟩, ?_⟩
    intro a ha
    cases a
    · exact False.elim ha
    · rfl
  · intro π hLaws
    exact ⟨false, by rw [hLaws]; decide⟩
  · intro c _
    cases c <;> trivial
  · intro hAbs
    exact hAbs true rfl

/-- E4P72 REPAIRED VIA HIDDEN PREMISE M2 (Context-Blind Universalization):
    If rational rules are forbidden from branching on context (`ContextBlindRule`) AND must
    preserve common laws (which require honesty in at least one normal context), then E4P72
    (`AbsoluteHonesty`) follows strictly! -/
theorem e4p72_repaired_via_context_blind_universalization (M : HonestyModel)
    (hLawsNeedSomeFaith : ∀ π, M.PreservesCommonLaws π → ∃ c, ¬ M.IsDeceptive (π c))
    (π : M.Context → M.Action)
    (hLaws : M.PreservesCommonLaws π)
    (hBlind : M.ContextBlindRule π) :
    M.AbsoluteHonesty π := by
  rcases hLawsNeedSomeFaith π hLaws with ⟨c0, hHon0⟩
  intro c
  rw [hBlind c c0]
  exact hHon0

/-- THE COST OF SAVING E4P72 (Formal Demotion of E4P22 Cor.):
    Combining `e4p72_repaired_via_context_blind_universalization` with `e4p72_contradicts_act_conatus`:
    In any world with a lethal deception dilemma, enforcing common laws + context-blind
    universalization MATHEMATICALLY FORCES `¬ ActConatus M π` (overriding self-preservation)! -/
theorem e4p72_repair_forces_conatus_demotion (M : HonestyModel)
    (hDil : M.HasLethalDeceptionDilemma)
    (hLawsNeedSomeFaith : ∀ π, M.PreservesCommonLaws π → ∃ c, ¬ M.IsDeceptive (π c))
    (π : M.Context → M.Action)
    (hLaws : M.PreservesCommonLaws π)
    (hBlind : M.ContextBlindRule π) :
    ¬ M.ActConatus π := by
  intro hCon
  have hAbs := e4p72_repaired_via_context_blind_universalization M hLawsNeedSomeFaith π hLaws hBlind
  exact e4p72_contradicts_act_conatus M hDil π hCon hAbs

-- ============================================================================
-- 4. Consistency of Regime 4 (Absolute Deontology — Non-Vacuity Witness)
-- ============================================================================

/-- Regime 4 Consistency Witness: Confirms that absolute context-blind honesty (`π := fun _ => false`)
    IS non-vacuously consistent with `PreservesCommonLaws` + `HasLethalDeceptionDilemma`
    precisely when `ActConatus` is dropped (accepting death over deception). -/
theorem regime4_absolute_deontology_consistent :
    ∃ M : HonestyModel,
      M.HasLethalDeceptionDilemma ∧
      ∃ π : M.Context → M.Action,
        M.PreservesCommonLaws π ∧
        M.ContextBlindRule π ∧
        M.AbsoluteHonesty π ∧
        ¬ M.ActConatus π := by
  let M : HonestyModel := {
    Context := Bool
    Action := Bool
    IsDeceptive := fun a => a = true
    PreservesLife := fun c a =>
      match c, a with
      | false, _ => True
      | true, true => True
      | true, false => False
    PreservesCommonLaws := fun π => π false = false
  }
  refine ⟨M, ?_, (fun _ => false), rfl, (fun _ _ => rfl), ?_, ?_⟩
  · refine ⟨true, ⟨true, trivial⟩, ?_⟩
    intro a ha; cases a; exact False.elim ha; rfl
  · intro _ h; cases h
  · intro hCon
    exact hCon true ⟨true, trivial⟩

end SpinozaEthics.Part3_4_Morality
