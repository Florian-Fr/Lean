import SphericalRips.RipsThresholdSupport
import SphericalRips.RipsThresholdOpen
import SphericalRips.RipsThresholdKKT
import Mathlib.Topology.Order.Lattice
import Mathlib.Data.Set.Card
import SphericalRips.RipsScales

/-!
# The pentagon threshold, "only if" (Theorem `thm:pent`)

Manuscript `SphericalRips.tex`, Theorem `thm:pent`: *every set of `d + 3` distinct points
of `S^n` of diameter less than `ζ_{n-1}` whose balancing polytope is an `m`-gon with `m ≥ 5` has
`m = 5` and diameter at least `r*_n`.*

Here the balancing polytope is `P(Y) = {p | Balanced Y p}` (`Balanced`), and "an `m`-gon
with `m ≥ 5`" is encoded as "at least five extreme points" (Mathlib `Set.extremePoints`); the
diameter bound is stated with inner products (`⟪yᵢ, yⱼ⟫ ≤ cos r*_n = -α*_n` for some pair) and
with the geodesic distance `arccos ⟪yᵢ, yⱼ⟫`.

The proof follows the manuscript: maximize the smallest inner product over configurations with
the same labelled polygon type (compactness, `isClosed_ZP`, `BandConfig.eventually_ZP`), take
the equilibrium stress of a maximizer (`exists_stress_of_localMax`), show that every point has
positive stressed degree (`BandConfig.posStress_of_stress`) and apply Proposition
`prop:pentstress` (`PosStressSupport.pentstress`, `PosStressSupport.not_six`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset Real Filter Topology
open scoped RealInnerProductSpace

namespace SphericalRips

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {x : ι → Eu d} {α : ℝ}

/-! ## Vertices and extreme points -/

/-- A variation vanishing at a prescribed coordinate. -/
theorem BandConfig.exists_V0_zero_at' (hB : BandConfig x α) (z : ι) :
    ∃ v ∈ V0 x, v ≠ 0 ∧ v z = 0 := by
  by_contra h; push Not at h
  have hinj : InjPair x z z := fun v hv h1 _ => by
    by_contra hne; exact h v hv hne h1
  obtain ⟨v, -, h1, h2⟩ := hB.exists_of_inj hinj 1 0
  rw [h1] at h2; exact one_ne_zero h2

/-- **Vertices are the extreme points of the balancing polytope.** -/
theorem BandConfig.mem_extremePoints_iff (hB : BandConfig x α) (p : ι → ℝ) :
    p ∈ Set.extremePoints ℝ {q | Balanced x q} ↔ IsVertex x p := by
  rw [mem_extremePoints]
  constructor
  · rintro ⟨hp, hext⟩
    refine ⟨hp, ?_⟩
    by_contra hnv; push Not at hnv
    obtain ⟨a, ha⟩ : ∃ a, ∀ b, b ≠ a → 0 < p b := by
      by_cases hz : ∃ a, p a = 0
      · obtain ⟨a, ha⟩ := hz
        exact ⟨a, fun b hba => lt_of_le_of_ne (hp.1 b) (fun e => hnv b a hba e.symm ha)⟩
      · push Not at hz
        have ⟨i⟩ : Nonempty ι := by rw [← Fintype.card_pos_iff, hB.card]; omega
        exact ⟨i, fun b _ => lt_of_le_of_ne (hp.1 b) (Ne.symm (hz b))⟩
    obtain ⟨v, hv, hv0, hva⟩ := hB.exists_V0_zero_at' a
    have move : ∀ u : ι → ℝ, u ∈ V0 x → u ≠ 0 → u a = 0 →
        ∃ t : ℝ, 0 < t ∧ Balanced x (p + t • u) := by
      intro u hu hu0 hua
      obtain ⟨t, hbal, k, hk, hzero⟩ := exists_new_zero hp hu hu0
      have hka : k ≠ a := fun e => by rw [e, hua] at hk; exact lt_irrefl _ hk
      have hpk := ha k hka
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hzero
      refine ⟨t, ?_, hbal⟩
      nlinarith
    obtain ⟨t₁, ht₁, hb₁⟩ := move v hv hv0 hva
    obtain ⟨t₂, ht₂, hb₂⟩ := move (-v) (neg_mem hv) (neg_ne_zero.mpr hv0) (by simp [hva])
    have hseg : p ∈ openSegment ℝ (p + t₁ • v) (p + t₂ • -v) := by
      refine ⟨t₂ / (t₁ + t₂), t₁ / (t₁ + t₂), by positivity, by positivity, by
        field_simp; ring, ?_⟩
      ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
      field_simp; ring
    have := (hext _ hb₁ _ hb₂ hseg).1
    have h2 : t₁ • v = 0 := by
      have := congrArg (fun q => q - p) this; simpa using this
    rcases smul_eq_zero.mp h2 with h | h
    · linarith
    · exact hv0 h
  · rintro ⟨hp, a, b, hab, ha, hb⟩
    refine ⟨hp, fun q₁ hq₁ q₂ hq₂ hseg => ?_⟩
    obtain ⟨s, t, hs, ht, hst, hsum⟩ := hseg
    have hz : ∀ c, p c = 0 → q₁ c = 0 ∧ q₂ c = 0 := by
      intro c hc
      have e := congrFun hsum c
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hc] at e
      have h1 := hq₁.1 c; have h2 := hq₂.1 c
      constructor <;> nlinarith [mul_nonneg hs.le h1, mul_nonneg ht.le h2]
    exact ⟨hB.vertex_unique hq₁ hp hab (hz a ha).1 (hz b hb).1 ha hb,
      hB.vertex_unique hq₂ hp hab (hz a ha).2 (hz b hb).2 ha hb⟩

/-- `k` distinct elements of a set of cardinality at least `k`. -/
theorem exists_fin_of_le_ncard {β : Type*} {s : Set β} {k : ℕ} (hk : 0 < k) (h : k ≤ s.ncard) :
    ∃ f : Fin k → β, Function.Injective f ∧ ∀ i, f i ∈ s := by
  have hfin : s.Finite := Set.finite_of_ncard_pos (by omega)
  set t := hfin.toFinset
  have ht : t.card = s.ncard := (Set.ncard_eq_toFinset_card s hfin).symm
  refine ⟨fun i => (t.equivFin.symm (Fin.castLE (by omega) i) : β), fun i j hij => ?_,
    fun i => (Set.Finite.mem_toFinset hfin).mp (t.equivFin.symm _).2⟩
  have := t.equivFin.symm.injective (Subtype.ext hij)
  exact Fin.castLE_injective _ this

/-- Vertices transfer along an inclusion of labelled polygon types. -/
theorem vertices_transfer {d' : ℕ} {y : ι → Eu d'} {β : ℝ} (hBx : BandConfig x α)
    (hBy : BandConfig y β) (hZP : ∀ a b, a ≠ b → ZP x a b → ZP y a b) {k : ℕ}
    (p : Fin k → ι → ℝ) (hinj : Function.Injective p) (hv : ∀ i, IsVertex x (p i)) :
    ∃ q : Fin k → ι → ℝ, Function.Injective q ∧ ∀ i, IsVertex y (q i) := by
  have hz : ∀ i, ∃ a b, a ≠ b ∧ p i a = 0 ∧ p i b = 0 := fun i => (hv i).2
  choose a b hab ha hb using hz
  have hq : ∀ i, ∃ q, Balanced y q ∧ q (a i) = 0 ∧ q (b i) = 0 := fun i =>
    hZP _ _ (hab i) ⟨p i, (hv i).1, ha i, hb i⟩
  choose q hqb hqa hqb' using hq
  refine ⟨q, fun i j hij => ?_, fun i => ⟨hqb i, a i, b i, hab i, hqa i, hqb' i⟩⟩
  have v1 := hBy.vertex_other_zero ⟨hqb i, a i, b i, hab i, hqa i, hqb' i⟩ (hqa i)
  obtain ⟨c, -, hc, honly⟩ := v1
  have hzi : ∀ e, q i e = 0 → p i e = 0 := by
    intro e he
    rcases honly e he with h | h
    · rw [h]; exact ha i
    · rcases honly (b i) (hqb' i) with h' | h'
      · exact absurd h' (hab i).symm
      · rw [h, ← h']; exact hb i
  apply hinj
  exact hBx.vertex_unique (hv i).1 (hv j).1 (hab j) (hzi _ (by rw [hij]; exact hqa j))
    (hzi _ (by rw [hij]; exact hqb' j)) (ha j) (hb j)

/-- A configuration of unit vectors with a balanced probability vector has a pair with negative
inner product. -/
theorem exists_neg_inner_of_balanced (hx : IsUnit x) {p : ι → ℝ} (hp : Balanced x p) :
    ∃ i j, i ≠ j ∧ ⟪x i, x j⟫ < 0 := by
  by_contra h; push Not at h
  have e : ‖∑ i, p i • x i‖ ^ 2 = ∑ i, ∑ j, p i * p j * ⟪x i, x j⟫ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine sum_congr rfl fun i _ => ?_
    rw [inner_sum]; refine sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  rw [hp.2.2, norm_zero, zero_pow two_ne_zero] at e
  have hge : ∀ i, p i * p i ≤ ∑ j, p i * p j * ⟪x i, x j⟫ := by
    intro i
    rw [← add_sum_erase _ _ (mem_univ i)]
    rw [real_inner_self_eq_norm_sq, hx i, one_pow, mul_one]
    have : 0 ≤ ∑ j ∈ univ.erase i, p i * p j * ⟪x i, x j⟫ := sum_nonneg fun j hj =>
      mul_nonneg (mul_nonneg (hp.1 i) (hp.1 j)) (h i j (Ne.symm (ne_of_mem_erase hj)))
    linarith
  have hsq : ∑ i, p i * p i ≤ 0 := by rw [e]; exact sum_le_sum fun i _ => hge i
  have : ∀ i, p i = 0 := fun i => by
    have := (sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (p j)).mp
      (le_antisymm hsq (sum_nonneg fun j _ => mul_self_nonneg _)) i (mem_univ _)
    exact mul_self_eq_zero.mp this
  have h1 := hp.2.1; simp [this] at h1

theorem one_le_dim_of_unit (hx : IsUnit x) [Nonempty ι] : 1 ≤ d := by
  rcases Nat.eq_zero_or_pos d with h | h
  · subst h
    obtain ⟨i⟩ := ‹Nonempty ι›
    have := hx i
    rw [Subsingleton.elim (x i) 0, norm_zero] at this; exact absurd this zero_ne_one
  · exact h

/-! ## The reduction to a stressed configuration -/

/-- **A maximizer of the smallest inner product is stressed** (proof of Theorem `thm:pent`).
Let `y` be `d + 3` unit vectors with pair bound `c₀ > -1/(d-1)` and five distinct vertices.  If
`X₀` has the same labelled polygon type, pair bound `c ≥ c₀`, and every configuration of unit
vectors with pair bound `c₀` and the same type has a pair with inner product at most `c`, then
`X₀` is positively stressed at `-c`. -/
theorem stressed_of_max (y : ι → Eu d) (hy : IsUnit y) (hcard : Fintype.card ι = d + 3)
    {c₀ : ℝ} (hc₀ : ∀ i j, i ≠ j → c₀ ≤ ⟪y i, y j⟫) (hband : -c₀ * ((d : ℝ) - 1) < 1)
    (hV : FiveVertices y) (X₀ : ι → Eu d) (hX₀ : IsUnit X₀)
    (hZP : ∀ a b, a ≠ b → (ZP X₀ a b ↔ ZP y a b)) {c : ℝ}
    (hcmin : ∀ i j, i ≠ j → c ≤ ⟪X₀ i, X₀ j⟫) (hcc₀ : c₀ ≤ c)
    (hmax : ∀ X : ι → Eu d, IsUnit X → (∀ i j, i ≠ j → c₀ ≤ ⟪X i, X j⟫) →
      (∀ a b, a ≠ b → (ZP X a b ↔ ZP y a b)) → ∃ i j, i ≠ j ∧ ⟪X i, X j⟫ ≤ c) :
    ∃ w, PosStressSupport X₀ (-c) w := by
  have hne : Nonempty ι := by rw [← Fintype.card_pos_iff, hcard]; omega
  have hd := one_le_dim_of_unit hy
  have hdR : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hc₀neg : c₀ < 0 := by
    obtain ⟨p, -, hpv⟩ := hV
    obtain ⟨i, j, hij, hlt⟩ := exists_neg_inner_of_balanced hy (hpv 0).1
    linarith [hc₀ i j hij]
  have hBand : ∀ X : ι → Eu d, IsUnit X → (∀ i j, i ≠ j → c₀ ≤ ⟪X i, X j⟫) →
      BandConfig X (-c₀) := fun X hX hXc =>
    ⟨hX, hcard, by linarith, hband, fun i j hij => by rw [neg_neg]; exact hXc i j hij⟩
  have hX₀c₀ : ∀ i j, i ≠ j → c₀ ≤ ⟪X₀ i, X₀ j⟫ := fun i j hij => hcc₀.trans (hcmin i j hij)
  have hB₀ := hBand X₀ hX₀ hX₀c₀
  obtain ⟨p, hpinj, hpv⟩ := hV
  obtain ⟨q, hqinj, hqv⟩ := vertices_transfer (hBand y hy hc₀) hB₀
    (fun a b hab h => (hZP a b hab).mpr h) p hpinj hpv
  have hcneg : c < 0 := by
    obtain ⟨i, j, hij, hlt⟩ := exists_neg_inner_of_balanced hX₀ (hqv 0).1
    linarith [hcmin i j hij]
  have hB : BandConfig X₀ (-c) := ⟨hX₀, hcard, by linarith,
    by nlinarith, fun i j hij => by rw [neg_neg]; exact hcmin i j hij⟩
  -- `X₀` is a local maximum of the smallest inner product
  have htype : ∀ᶠ X in 𝓝 X₀, ∀ e : ι × ι, e.1 ≠ e.2 → (ZP X e.1 e.2 ↔ ZP y e.1 e.2) := by
    rw [eventually_all]; intro e
    by_cases he : e.1 = e.2
    · exact Eventually.of_forall fun _ h => absurd he h
    by_cases hy' : ZP y e.1 e.2
    · filter_upwards [hB₀.eventually_ZP he ((hZP _ _ he).mpr hy')] with X hX _
      exact iff_of_true hX hy'
    · have hX₀' : ¬ZP X₀ e.1 e.2 := fun h => hy' ((hZP _ _ he).mp h)
      filter_upwards [(isClosed_ZP e.1 e.2).isOpen_compl.mem_nhds hX₀'] with X hX _
      exact iff_of_false hX hy'
  have hloc : ∀ᶠ X in 𝓝 X₀, IsUnit X → ∃ i j, i ≠ j ∧ ⟪X i, X j⟫ ≤ c := by
    filter_upwards [htype] with X hX hXu
    by_cases hpb : ∀ i j, i ≠ j → c₀ ≤ ⟪X i, X j⟫
    · exact hmax X hXu hpb fun a b hab => hX (a, b) hab
    · push Not at hpb
      obtain ⟨i, j, hij, hlt⟩ := hpb
      exact ⟨i, j, hij, by linarith⟩
  obtain ⟨w, hw, hw0⟩ := exists_stress_of_localMax X₀ hX₀ hcneg hcmin hloc
  have hV₀ : FiveVertices X₀ := ⟨q, hqinj, hqv⟩
  exact ⟨w, hB.posStress_of_stress (hB.injective_of_five hV₀) hV₀ hw hw0⟩

/-- **The minimax step of the proof of Theorem `thm:pent`.**  For a configuration `y` of
`d + 3` unit vectors with pair bound `c₀ > -1/(d-1)` whose balancing polytope has five distinct
vertices, there is a positively stressed configuration `X` with the same labelled polygon type
whose smallest inner product `-a` is at least `c₀` and is the largest smallest inner product
among configurations with pair bound `c₀` and the same type. -/
theorem exists_stressed_of_five (y : ι → Eu d) (hy : IsUnit y) (hcard : Fintype.card ι = d + 3)
    {c₀ : ℝ} (hc₀ : ∀ i j, i ≠ j → c₀ ≤ ⟪y i, y j⟫) (hband : -c₀ * ((d : ℝ) - 1) < 1)
    (hV : FiveVertices y) :
    ∃ (X : ι → Eu d) (a : ℝ) (w : ι → ι → ℝ), PosStressSupport X a w ∧ c₀ ≤ -a ∧
      (∀ a b, a ≠ b → (ZP X a b ↔ ZP y a b)) ∧
      ∀ Z : ι → Eu d, IsUnit Z → (∀ i j, i ≠ j → c₀ ≤ ⟪Z i, Z j⟫) →
        (∀ a b, a ≠ b → (ZP Z a b ↔ ZP y a b)) → ∃ i j, i ≠ j ∧ ⟪Z i, Z j⟫ ≤ -a := by
  have hne : Nonempty ι := by rw [← Fintype.card_pos_iff, hcard]; omega
  set Kbig : Set (ι → Eu d) := {X | IsUnit X ∧ ∀ i j, i ≠ j → c₀ ≤ ⟪X i, X j⟫} with hKbig
  have hBand : ∀ X ∈ Kbig, BandConfig X (-c₀) := by
    have hc₀neg : c₀ < 0 := by
      obtain ⟨p, -, hpv⟩ := hV
      obtain ⟨i, j, hij, hlt⟩ := exists_neg_inner_of_balanced hy (hpv 0).1
      linarith [hc₀ i j hij]
    exact fun X hX =>
      ⟨hX.1, hcard, by linarith, hband, fun i j hij => by rw [neg_neg]; exact hX.2 i j hij⟩
  have hKbig_closed : IsClosed Kbig := by
    show IsClosed ({X : ι → Eu d | ∀ k, ‖X k‖ = 1} ∩
      {X | ∀ i j, i ≠ j → c₀ ≤ ⟪X i, X j⟫})
    refine IsClosed.inter ?_ ?_
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun k => isClosed_eq (continuous_apply k).norm continuous_const
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le continuous_const ((continuous_apply i).inner (continuous_apply j))
  have hKbig_cpt : IsCompact Kbig := by
    refine (isCompact_univ_pi fun _ => isCompact_closedBall (0 : Eu d) 1).of_isClosed_subset
      hKbig_closed fun X hX k _ => ?_
    rw [Metric.mem_closedBall, dist_zero_right, hX.1 k]
  set K : Set (ι → Eu d) := {X | X ∈ Kbig ∧ ∀ a b, a ≠ b → (ZP X a b ↔ ZP y a b)} with hK
  have hK_closed : IsClosed K := by
    refine isClosed_of_closure_subset fun X hX => ?_
    have hXb : X ∈ Kbig :=
      hKbig_closed.closure_subset (closure_mono (fun Z (hZ : Z ∈ K) => hZ.1) hX)
    refine ⟨hXb, fun a b hab => ?_⟩
    by_cases hy' : ZP y a b
    · refine iff_of_true ?_ hy'
      exact (isClosed_ZP a b).closure_subset
        (closure_mono (fun Z (hZ : Z ∈ K) => (hZ.2 a b hab).mpr hy') hX)
    · refine iff_of_false (fun hX' => hy' ?_) hy'
      have h1 := (hBand X hXb).eventually_ZP hab hX'
      have h2 := mem_closure_iff_frequently.mp hX
      obtain ⟨Z, hZK, hZ⟩ := (h2.and_eventually h1).exists
      exact (hZK.2 a b hab).mp hZ
  have hK_cpt : IsCompact K := hKbig_cpt.of_isClosed_subset hK_closed fun X hX => hX.1
  have hyK : y ∈ K := ⟨⟨hy, hc₀⟩, fun _ _ _ => Iff.rfl⟩
  have hoff : (univ.offDiag : Finset (ι × ι)).Nonempty := by
    obtain ⟨p, -, hpv⟩ := hV
    obtain ⟨i, j, hij, -⟩ := exists_neg_inner_of_balanced hy (hpv 0).1
    exact ⟨(i, j), by simp [hij]⟩
  set f : (ι → Eu d) → ℝ := fun X => univ.offDiag.inf' hoff fun e => ⟪X e.1, X e.2⟫ with hf
  have hfc : Continuous f := Continuous.finset_inf'_apply hoff fun e _ =>
    (continuous_apply e.1).inner (continuous_apply e.2)
  have hf_le : ∀ X i j, i ≠ j → f X ≤ ⟪X i, X j⟫ := fun X i j hij =>
    inf'_le (fun e : ι × ι => ⟪X e.1, X e.2⟫) (by simp [hij] : (i, j) ∈ univ.offDiag)
  have hf_eq : ∀ X, ∃ i j, i ≠ j ∧ f X = ⟪X i, X j⟫ := fun X => by
    obtain ⟨e, he, heq⟩ := exists_mem_eq_inf' hoff fun e : ι × ι => ⟪X e.1, X e.2⟫
    simp only [mem_offDiag, mem_univ, true_and] at he
    exact ⟨e.1, e.2, he, heq⟩
  obtain ⟨X₀, hX₀K, hmax⟩ := hK_cpt.exists_isMaxOn ⟨y, hyK⟩ hfc.continuousOn
  have hcc₀ : c₀ ≤ f X₀ := by
    obtain ⟨i, j, hij, heq⟩ := hf_eq X₀
    rw [heq]; exact hX₀K.1.2 i j hij
  have hmax' : ∀ Z : ι → Eu d, IsUnit Z → (∀ i j, i ≠ j → c₀ ≤ ⟪Z i, Z j⟫) →
      (∀ a b, a ≠ b → (ZP Z a b ↔ ZP y a b)) → ∃ i j, i ≠ j ∧ ⟪Z i, Z j⟫ ≤ f X₀ := by
    intro Z hZ hZc hZt
    obtain ⟨i, j, hij, heq⟩ := hf_eq Z
    exact ⟨i, j, hij, by rw [← heq]; exact hmax ⟨⟨hZ, hZc⟩, hZt⟩⟩
  obtain ⟨w, hw⟩ := stressed_of_max y hy hcard hc₀ hband hV X₀ hX₀K.1.1 hX₀K.2
    (fun i j hij => hf_le X₀ i j hij) hcc₀ hmax'
  exact ⟨X₀, -f X₀, w, hw, by rw [neg_neg]; exact hcc₀, hX₀K.2, by rw [neg_neg]; exact hmax'⟩

/-! ## Theorem `thm:pent`, "only if" -/

/-- **Theorem `thm:pent`, vertex form.**  Let `n ≥ 2` and let `y` be `n + 4` unit vectors of
`ℝ^{n+1}` with pairwise inner products `> -1/n` whose balancing polytope has five distinct
vertices.  Then it has no six distinct vertices, and some pair has inner product at most
`-α*_n`. -/
theorem pent_threshold_five {n : ℕ} (hn : 2 ≤ n) (hcard : Fintype.card ι = n + 4)
    (y : ι → Eu (n + 1)) (hy : IsUnit y) (hband : ∀ i j, i ≠ j → -1 / (n : ℝ) < ⟪y i, y j⟫)
    (hV : FiveVertices y) :
    (∀ p : Fin 6 → ι → ℝ, Function.Injective p → (∀ k, IsVertex y (p k)) → False) ∧
      ∃ i j, i ≠ j ∧ ⟪y i, y j⟫ ≤ -alphaStar n := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hoff : (univ.offDiag : Finset (ι × ι)).Nonempty := by
    have : 1 < Fintype.card ι := by omega
    obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card this
    exact ⟨(i, j), by simp [hij]⟩
  set c₀ := univ.offDiag.inf' hoff fun e : ι × ι => ⟪y e.1, y e.2⟫ with hc₀def
  have hc₀ : ∀ i j, i ≠ j → c₀ ≤ ⟪y i, y j⟫ := fun i j hij =>
    inf'_le (fun e : ι × ι => ⟪y e.1, y e.2⟫) (by simp [hij] : (i, j) ∈ univ.offDiag)
  obtain ⟨⟨i₀, j₀⟩, he₀, hc₀eq⟩ := exists_mem_eq_inf' hoff fun e : ι × ι => ⟪y e.1, y e.2⟫
  simp only [mem_offDiag, mem_univ, true_and] at he₀
  have hc₀band : -1 / (n : ℝ) < c₀ := by rw [hc₀def, hc₀eq]; exact hband i₀ j₀ he₀
  have hband' : -c₀ * (((n + 1 : ℕ) : ℝ) - 1) < 1 := by
    push_cast
    have h1 : -1 / (n : ℝ) * n = -1 := by field_simp
    nlinarith
  have hcard' : Fintype.card ι = (n + 1) + 3 := by omega
  obtain ⟨p, hpinj, hpv⟩ := hV
  obtain ⟨X, a, w, hS, hca, hZP, -⟩ :=
    exists_stressed_of_five y hy hcard' hc₀ hband' ⟨p, hpinj, hpv⟩
  have hBy : BandConfig y (-c₀) := ⟨hy, hcard', by linarith [hS.pos], hband',
    fun i j hij => by rw [neg_neg]; exact hc₀ i j hij⟩
  obtain ⟨q, hqinj, hqv⟩ := vertices_transfer hBy hS.toBandConfig
    (fun a b hab h => (hZP a b hab).mpr h) p hpinj hpv
  have hV : FiveVertices X := ⟨q, hqinj, hqv⟩
  refine ⟨fun p6 hp6inj hp6v => ?_, i₀, j₀, he₀, ?_⟩
  · obtain ⟨q6, hq6inj, hq6v⟩ := vertices_transfer hBy hS.toBandConfig
      (fun a b hab h => (hZP a b hab).mpr h) p6 hp6inj hp6v
    exact hS.not_six hV q6 hq6inj hq6v
  · have hps := (hS.pentstress hV).1
    rw [← hc₀eq, ← hc₀def]
    have hden : 0 < (n : ℝ) - 2 + √5 := by have := two_lt_sqrt5; linarith
    have e : (((n + 1 : ℕ) : ℝ) - 3 + √5) = (n : ℝ) - 2 + √5 := by push_cast; ring
    rw [e] at hps
    unfold alphaStar
    have : 1 / ((n : ℝ) - 2 + √5) ≤ a := by rw [div_le_iff₀ hden]; linarith
    linarith

/-- **Theorem `thm:pent` (pentagon threshold), hard direction.**  Let `n ≥ 2` and let
`y` be `n + 4` points of `S^n ⊂ ℝ^{n+1}` with pairwise inner products `> -1/n` (diameter less
than `ζ_{n-1}`) whose balancing polytope `P(y)` has at least five extreme points.  Then `P(y)`
has exactly five extreme points (`m = 5`), and some pair has inner product at most
`-α*_n = cos r*_n` (diameter at least `r*_n`). -/
theorem pent_threshold {n : ℕ} (hn : 2 ≤ n) (hcard : Fintype.card ι = n + 4) (y : ι → Eu (n + 1))
    (hy : IsUnit y) (hband : ∀ i j, i ≠ j → -1 / (n : ℝ) < ⟪y i, y j⟫)
    (h5 : 5 ≤ (Set.extremePoints ℝ {p | Balanced y p}).ncard) :
    (Set.extremePoints ℝ {p | Balanced y p}).ncard = 5 ∧
      ∃ i j, i ≠ j ∧ ⟪y i, y j⟫ ≤ -alphaStar n := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hcard' : Fintype.card ι = (n + 1) + 3 := by omega
  have hoff : (univ.offDiag : Finset (ι × ι)).Nonempty := by
    have : 1 < Fintype.card ι := by omega
    obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card this
    exact ⟨(i, j), by simp [hij]⟩
  set c₀ := univ.offDiag.inf' hoff fun e : ι × ι => ⟪y e.1, y e.2⟫ with hc₀def
  have hc₀ : ∀ i j, i ≠ j → c₀ ≤ ⟪y i, y j⟫ := fun i j hij =>
    inf'_le (fun e : ι × ι => ⟪y e.1, y e.2⟫) (by simp [hij] : (i, j) ∈ univ.offDiag)
  obtain ⟨⟨i₀, j₀⟩, he₀, hc₀eq⟩ := exists_mem_eq_inf' hoff fun e : ι × ι => ⟪y e.1, y e.2⟫
  simp only [mem_offDiag, mem_univ, true_and] at he₀
  have hc₀band : -1 / (n : ℝ) < c₀ := by rw [hc₀def, hc₀eq]; exact hband i₀ j₀ he₀
  have hband' : -c₀ * (((n + 1 : ℕ) : ℝ) - 1) < 1 := by
    push_cast
    have h1 : -1 / (n : ℝ) * n = -1 := by field_simp
    nlinarith
  obtain ⟨p₀, -, hp₀⟩ := exists_fin_of_le_ncard (by omega : 0 < 5) h5
  have hBy : BandConfig y (-c₀) := by
    refine ⟨hy, hcard', ?_, hband', fun i j hij => by rw [neg_neg]; exact hc₀ i j hij⟩
    obtain ⟨i, j, hij, hlt⟩ := exists_neg_inner_of_balanced hy (hp₀ 0).1
    linarith [hc₀ i j hij]
  have hy5 : ∀ k, 0 < k → k ≤ (Set.extremePoints ℝ {p | Balanced y p}).ncard →
      ∃ p : Fin k → ι → ℝ, Function.Injective p ∧ ∀ i, IsVertex y (p i) := by
    intro k hk hle
    obtain ⟨p, hpinj, hpe⟩ := exists_fin_of_le_ncard hk hle
    exact ⟨p, hpinj, fun i => (hBy.mem_extremePoints_iff _).mp (hpe i)⟩
  obtain ⟨h6, hpair⟩ := pent_threshold_five hn hcard y hy hband (hy5 5 (by omega) h5)
  refine ⟨le_antisymm ?_ h5, hpair⟩
  by_contra h6'; push Not at h6'
  obtain ⟨p6, hp6inj, hp6v⟩ := hy5 6 (by omega) (by omega)
  exact h6 p6 hp6inj hp6v

/-- **Theorem `thm:pent`, geodesic form.**  If `n + 4` points of `S^n` have pairwise distances
less than `ζ_{n-1}` and their balancing polytope has at least five extreme points, then it has
exactly five, and the configuration has diameter at least `r*_n`. -/
theorem pent_threshold_arccos {n : ℕ} (hn : 2 ≤ n) (hcard : Fintype.card ι = n + 4)
    (y : ι → Eu (n + 1)) (hy : IsUnit y)
    (hband : ∀ i j, i ≠ j → arccos ⟪y i, y j⟫ < zeta (n - 1))
    (h5 : 5 ≤ (Set.extremePoints ℝ {p | Balanced y p}).ncard) :
    (Set.extremePoints ℝ {p | Balanced y p}).ncard = 5 ∧
      ∃ i j, i ≠ j ∧ rStar n ≤ arccos ⟪y i, y j⟫ := by
  have hz : zeta (n - 1) = arccos (-1 / (n : ℝ)) := by
    rw [zeta]; congr 2; push_cast [show 1 ≤ n by omega]; ring
  have hb : ∀ i j, i ≠ j → -1 / (n : ℝ) < ⟪y i, y j⟫ := by
    intro i j hij
    by_contra h; push Not at h
    have := arccos_le_arccos h
    rw [← hz] at this; linarith [hband i j hij]
  obtain ⟨h1, i, j, hij, hle⟩ := pent_threshold hn hcard y hy hb h5
  exact ⟨h1, i, j, hij, by rw [rStar_eq]; exact arccos_le_arccos hle⟩

/-- **Pentagonal two-cells exist only if `r > r*_n`** (Theorem `thm:pent`).  If `n + 4` points
of `S^n` form a strict clique at a scale `r ≤ r*_n` (all pairwise distances `< r`), their
balancing polytope has at most four extreme points. -/
theorem no_pentagon_of_le_rStar {n : ℕ} (hn : 2 ≤ n) (hcard : Fintype.card ι = n + 4)
    (y : ι → Eu (n + 1)) (hy : IsUnit y) {r : ℝ} (hr : r ≤ rStar n)
    (hclique : ∀ i j, i ≠ j → arccos ⟪y i, y j⟫ < r) :
    (Set.extremePoints ℝ {p | Balanced y p}).ncard ≤ 4 := by
  by_contra h5; push Not at h5
  have hlt := rStar_lt_zeta_pred (by omega : 1 ≤ n)
  obtain ⟨-, i, j, hij, hle⟩ := pent_threshold_arccos hn hcard y hy
    (fun i j hij => by linarith [hclique i j hij]) h5
  linarith [hclique i j hij]

/-! ## The equality case: configurations at the threshold are stressed -/

/-- **Theorem `thm:pent`, equality case, minimization step.**  If `n + 4` unit vectors of
`ℝ^{n+1}` have all pairwise inner products at least `-α*_n` (diameter at most `r*_n`) and their
balancing polytope has five distinct vertices, then the configuration itself maximizes the
smallest inner product on its polygon type and hence carries an equilibrium stress at `α*_n`
with positive degree at every point (the manuscript: "If `Y` has diameter exactly `r*_n`, then
`Y` itself maximizes the smallest inner product on its component, and the same argument,
applied to `Y`, ..."). -/
theorem posStress_of_le_rStar {n : ℕ} (hn : 2 ≤ n) (hcard : Fintype.card ι = n + 4)
    (y : ι → Eu (n + 1)) (hy : IsUnit y) (hpb : ∀ i j, i ≠ j → -alphaStar n ≤ ⟪y i, y j⟫)
    (hV : FiveVertices y) : ∃ w, PosStressSupport y (alphaStar n) w := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hcard' : Fintype.card ι = (n + 1) + 3 := by omega
  have hden : 0 < (n : ℝ) - 2 + √5 := by have := two_lt_sqrt5; linarith
  have hαn : alphaStar n * n < 1 := by
    unfold alphaStar
    rw [one_div, inv_mul_lt_iff₀ hden]; have := two_lt_sqrt5; linarith
  have hband' : -(-alphaStar n) * (((n + 1 : ℕ) : ℝ) - 1) < 1 := by
    push_cast; rw [neg_neg]; linarith
  obtain ⟨X, a, w, hS, hca, hZP, hmax⟩ := exists_stressed_of_five y hy hcard' hpb hband' hV
  have hps := (hS.pentstress
    (by
      obtain ⟨p, hpinj, hpv⟩ := hV
      have hBy : BandConfig y (alphaStar n) := ⟨hy, hcard', alphaStar_pos (by omega),
        by push_cast; linarith, fun i j hij => hpb i j hij⟩
      obtain ⟨q, hqinj, hqv⟩ := vertices_transfer hBy hS.toBandConfig
        (fun a b hab h => (hZP a b hab).mpr h) p hpinj hpv
      exact ⟨q, hqinj, hqv⟩)).1
  have e : (((n + 1 : ℕ) : ℝ) - 3 + √5) = (n : ℝ) - 2 + √5 := by push_cast; ring
  rw [e] at hps
  have ha : alphaStar n ≤ a := by
    unfold alphaStar; rw [div_le_iff₀ hden]; linarith
  have h := stressed_of_max y hy hcard' hpb hband' hV y hy (fun _ _ _ => Iff.rfl)
    (c := -alphaStar n) hpb le_rfl (fun Z hZ hZc hZt => by
      obtain ⟨i, j, hij, hle⟩ := hmax Z hZ hZc hZt
      exact ⟨i, j, hij, by linarith⟩)
  rw [neg_neg] at h
  exact h

end SphericalRips
