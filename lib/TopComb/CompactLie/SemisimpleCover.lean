module

public import TopComb.CompactLie.SemisimpleCoverAveraging
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.Pi.Interval

/-!
# Covering groups of compact groups

Let `p : E → G` be a homomorphism of topological groups that is a covering map, with `E`
connected and `G` compact, connected, Hausdorff and first countable, and let `D = ker p`. With the
extension of additive maps `D → ℝ` by Haar averaging
(`TopComb.SemisimpleCover.exists_continuous_additive_extension`):

* `TopComb.SemisimpleCover.finite_ker_of_forall_eq_one`: if every continuous homomorphism
  `G → S¹` is trivial, then `D` is finite. An additive `ψ : D → ℤ` that is not zero extends to a
  continuous additive `h : E → ℝ`, and `x ↦ e^{2πi h(x)}` descends to a nontrivial continuous
  homomorphism `G → S¹`.
* `TopComb.SemisimpleCover.compactSpace_of_finite_ker`: if `D` is finite, then `E` is compact.
* `TopComb.SemisimpleCover.exists_isCompact_subgroup`: in general there is a compact subgroup
  `K ⊂ E` containing every commutator and meeting `D` in a finite set: the common kernel of the
  extensions `h₁, …, hₙ` of the coordinates of a map `D → ℤⁿ` with finite kernel.

These are the steps of the proof of Weyl's theorem (Bredon, *Introduction to Compact
Transformation Groups*, Theorem 0.6.10, p. 30) and of the conclusion "`G` is a torus" of Theorem
IV.9.3 (p. 216) that do not involve Lie algebras.
-/

@[expose] public section

open Set Topology Function Filter
open scoped Pointwise

namespace TopComb.SemisimpleCover

variable {E G : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {p : E →* G}

/-- **Additive maps preserve units and inverses**: an additive map from a group sends `1` to `0`
and inverses to negatives. -/
theorem additive_one_inv {M A : Type*} [Group M] [AddGroup A] {h : M → A}
    (hh : ∀ x y, h (x * y) = h x + h y) : h 1 = 0 ∧ ∀ x, h x⁻¹ = -h x := by
  have h1 : h 1 = 0 := by
    have := hh 1 1
    rw [mul_one] at this
    exact left_eq_add.1 this
  refine ⟨h1, fun x ↦ ?_⟩
  have := hh x x⁻¹
  rw [mul_inv_cancel, h1] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

/-- **A finite kernel gives a compact covering group.** If `ker p` is finite, then `E = L · ker p`
is compact, for the compact set `L` of `exists_isCompact_mul_ker`. -/
theorem compactSpace_of_finite_ker [CompactSpace G] [ConnectedSpace G]
    [LocallyCompactSpace E] (hp : IsCoveringMap p) (hfin : Finite p.ker) : CompactSpace E := by
  obtain ⟨L, hLc, -, -, hL⟩ := exists_isCompact_mul_ker hp
  have hD : IsCompact (p.ker : Set E) := (Set.toFinite (p.ker : Set E)).isCompact
  have : L * (p.ker : Set E) = univ := eq_univ_of_forall fun x ↦ by
    obtain ⟨l, hl, hk⟩ := hL x
    exact Set.mem_mul.2 ⟨l, hl, _, hk, mul_inv_cancel_left l x⟩
  exact ⟨this ▸ hLc.mul hD⟩

omit [IsTopologicalGroup G] in
/-- **The kernel of a covering homomorphism is commutative**: the commutation hypothesis of
`exists_pi_int` for the kernel of a covering homomorphism. -/
theorem ker_mul_comm [PreconnectedSpace E] (hp : IsCoveringMap p) (a b : p.ker) :
    a * b = b * a :=
  Subtype.ext (Subgroup.mem_center_iff.1 (ker_le_center hp b.2) a)

/-- **Finite kernel from the absence of characters.** Let `p : E → G` be a covering homomorphism,
with `E` connected and `G` compact, connected, Hausdorff and first countable. If every continuous
homomorphism `G → S¹` is trivial, then `ker p` is finite. Otherwise `ker p`, finitely generated
and commutative, has an additive map `ψ : ker p → ℤ` with `ψ d ≠ 0` for some `d`; its extension
`h : E → ℝ` (`exists_continuous_additive_extension`) gives the continuous homomorphism
`x ↦ e^{2πi h(x)}`, trivial on `ker p`, which descends to `G`; it is not trivial, because the
connected image of `h` contains `0` and `ψ d` and hence a number that is not an integer. -/
theorem finite_ker_of_forall_eq_one [T2Space G] [CompactSpace G] [ConnectedSpace G]
    [FirstCountableTopology G] [ConnectedSpace E] (hp : IsCoveringMap p)
    (hG : ∀ φ : G →ₜ* Circle, φ = 1) : Finite p.ker := by
  have := locallyCompactSpace hp
  have : Group.FG p.ker := (Group.fg_iff_subgroup_fg _).2 (fg_ker hp)
  obtain ⟨n, ψ, hψ, hfin⟩ := exists_pi_int (D := p.ker) (ker_mul_comm hp)
  by_contra hinf
  obtain ⟨d, hd⟩ : ∃ d : p.ker, ψ d ≠ 0 := by
    by_contra! h
    exact hinf (Set.finite_univ_iff.1 (hfin.subset fun d _ ↦ h d))
  obtain ⟨i, hi⟩ : ∃ i, ψ d i ≠ 0 := by
    by_contra! h
    exact hd (funext h)
  obtain ⟨h, hhc, hhm, hhd⟩ := exists_continuous_additive_extension hp (fun d ↦ (ψ d i : ℝ))
    (fun a b ↦ by simp [hψ])
  have hsurj := surjective hp
  let σ := surjInv hsurj
  let φ₀ : E → Circle := fun x ↦ Circle.exp (2 * Real.pi * h x)
  have hφ₀m : ∀ x y, φ₀ (x * y) = φ₀ x * φ₀ y := fun x y ↦ by
    simp only [φ₀, hhm, mul_add, Circle.exp_add]
  have hφ₀k : ∀ k : p.ker, φ₀ k = 1 := fun k ↦
    Circle.exp_eq_one.2 ⟨ψ k i, by rw [hhd]; ring⟩
  have hφ₀p : ∀ x, φ₀ (σ (p x)) = φ₀ x := by
    intro x
    have hk : (σ (p x))⁻¹ * x ∈ p.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, surjInv_eq hsurj, inv_mul_cancel]
    have := hφ₀m (σ (p x)) ((σ (p x))⁻¹ * x)
    rw [mul_inv_cancel_left, hφ₀k ⟨_, hk⟩, mul_one] at this
    exact this.symm
  have h0 : h 1 = 0 := (additive_one_inv hhm).1
  let φ : G →ₜ* Circle :=
    { toFun := fun g ↦ φ₀ (σ g)
      map_one' := by
        rw [← map_one p, hφ₀p]
        simp [φ₀, h0]
      map_mul' := fun g g' ↦ by
        obtain ⟨x, rfl⟩ := hsurj g
        obtain ⟨y, rfl⟩ := hsurj g'
        rw [← map_mul, hφ₀p, hφ₀p, hφ₀p, hφ₀m]
      continuous_toFun := by
        refine (IsOpenQuotientMap.isQuotientMap
          ⟨hsurj, hp.continuous, hp.isOpenMap⟩).continuous_iff.2 ?_
        have : (fun g ↦ φ₀ (σ g)) ∘ p = φ₀ := funext hφ₀p
        rw [this]
        fun_prop }
  have h1 : ∀ x, φ₀ x = 1 := fun x ↦ by
    have := DFunLike.congr_fun (hG φ) (p x)
    change φ₀ (σ (p x)) = (1 : Circle) at this
    rwa [hφ₀p] at this
  have hint : ∀ x, ∃ m : ℤ, h x = m := fun x ↦ by
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 (h1 x)
    have h2 : (2 * Real.pi) ≠ 0 := by positivity
    exact ⟨m, mul_left_cancel₀ h2 (by rw [hm]; ring)⟩
  have hhalf : ∀ t : ℝ, t ∈ range h → ∃ m : ℤ, t = m := by
    rintro t ⟨x, rfl⟩
    exact hint x
  have hid : (ψ d i : ℝ) = h d := (hhd d).symm
  rcases lt_or_gt_of_ne hi with hneg | hpos
  · have hle' : ψ d i ≤ -1 := by omega
    have hle : (ψ d i : ℝ) ≤ -1 := by exact_mod_cast hle'
    obtain ⟨m, hm⟩ := hhalf (-1 / 2) (intermediate_value_univ (d : E) 1 hhc
      ⟨by rw [← hid]; linarith, by rw [h0]; norm_num⟩)
    have h1' : (m : ℝ) * 2 = -1 := by linarith
    have : m * 2 = -1 := by exact_mod_cast h1'
    omega
  · have hle' : 1 ≤ ψ d i := by omega
    have hle : (1 : ℝ) ≤ ψ d i := by exact_mod_cast hle'
    obtain ⟨m, hm⟩ := hhalf (1 / 2) (intermediate_value_univ 1 (d : E) hhc
      ⟨by rw [h0]; norm_num, by rw [← hid]; linarith⟩)
    have h1' : (m : ℝ) * 2 = 1 := by linarith
    have : m * 2 = 1 := by exact_mod_cast h1'
    omega

/-- **A compact subgroup containing the commutators.** Let `p : E → G` be a covering
homomorphism, with `E` connected and `G` compact, connected, Hausdorff and first countable. There
is a compact subgroup `K ⊂ E` containing every commutator `a b a⁻¹ b⁻¹` and meeting `ker p` in a
finite set. With `ψ : ker p → ℤⁿ` additive with finite kernel (`exists_pi_int`) and continuous
additive extensions `hᵢ : E → ℝ` of its coordinates, `K` is the common kernel of the `hᵢ`: if
`x = l d ∈ K` with `l` in the compact set `L` of `exists_isCompact_mul_ker` and `d ∈ ker p`, then
`ψ d = -h(l)` is bounded, so `d` lies in a finite set and `K ⊂ L · (finite set)`. -/
theorem exists_isCompact_subgroup [T2Space G] [CompactSpace G] [ConnectedSpace G]
    [FirstCountableTopology G] [ConnectedSpace E] (hp : IsCoveringMap p) :
    ∃ K : Subgroup E, IsCompact (K : Set E) ∧ (∀ a b : E, a * b * a⁻¹ * b⁻¹ ∈ K) ∧
      ((K : Set E) ∩ p.ker).Finite := by
  have := locallyCompactSpace hp
  have : Group.FG p.ker := (Group.fg_iff_subgroup_fg _).2 (fg_ker hp)
  obtain ⟨n, ψ, hψ, hfin⟩ := exists_pi_int (D := p.ker) (ker_mul_comm hp)
  choose h hhc hhm hhd using fun i : Fin n ↦ exists_continuous_additive_extension hp
    (fun d ↦ (ψ d i : ℝ)) (fun a b ↦ by simp [hψ])
  have h01 := fun i ↦ additive_one_inv (hhm i)
  let K : Subgroup E :=
    { carrier := {x | ∀ i, h i x = 0}
      mul_mem' := fun {a b} ha hb i ↦ by simp only [hhm, ha i, hb i, add_zero]
      one_mem' := fun i ↦ (h01 i).1
      inv_mem' := fun {a} ha i ↦ by simp only [(h01 i).2, ha i, neg_zero] }
  have hKc : IsClosed (K : Set E) := by
    have : (K : Set E) = ⋂ i, h i ⁻¹' {0} := by ext x; simp [K]
    rw [this]
    exact isClosed_iInter fun i ↦ isClosed_singleton.preimage (hhc i)
  refine ⟨K, ?_, fun a b i ↦ by simp only [hhm, (h01 i).2]; ring, ?_⟩
  · obtain ⟨L, hLc, -, -, hL⟩ := exists_isCompact_mul_ker hp
    let H : E → Fin n → ℝ := fun x i ↦ h i x
    obtain ⟨C, hC⟩ := hLc.exists_bound_of_continuousOn (f := H)
      (continuous_pi hhc).continuousOn
    let B : Set p.ker := ψ ⁻¹' Icc (fun _ ↦ -⌈C⌉) (fun _ ↦ ⌈C⌉)
    have hfib : ∀ v, (ψ ⁻¹' {v}).Finite := by
      intro v
      rcases (ψ ⁻¹' {v}).eq_empty_or_nonempty with he | ⟨d₀, hd₀⟩
      · rw [he]; exact finite_empty
      refine ((hfin.image (d₀ * ·))).subset fun d hd ↦ ⟨d₀⁻¹ * d, ?_, by simp⟩
      have h0 := additive_one_inv hψ
      simp only [mem_ofPred_eq, hψ, h0.2, mem_preimage, mem_singleton_iff] at hd hd₀ ⊢
      rw [hd, hd₀, neg_add_cancel]
    have hB : B.Finite := (Set.finite_Icc _ _).preimage' fun v _ ↦ hfib v
    refine ((hLc.mul (hB.image ((↑) : p.ker → E)).isCompact)).of_isClosed_subset hKc ?_
    intro x hx
    obtain ⟨l, hl, hk⟩ := hL x
    have hcoord : ∀ i, -⌈C⌉ ≤ ψ ⟨_, hk⟩ i ∧ ψ ⟨_, hk⟩ i ≤ ⌈C⌉ := by
      intro i
      have hlx : h i x = h i l + h i (l⁻¹ * x) := by rw [← hhm, mul_inv_cancel_left]
      have hval : (ψ ⟨_, hk⟩ i : ℝ) = - h i l := by
        rw [← hhd i ⟨_, hk⟩]
        have := hx i
        linarith
      have hbd : |h i l| ≤ C := (norm_le_pi_norm (H l) i).trans (hC l hl)
      have hC' : C ≤ ⌈C⌉ := Int.le_ceil C
      have h1 : (-⌈C⌉ : ℝ) ≤ ψ ⟨_, hk⟩ i := by
        rw [hval]; linarith [le_abs_self (h i l)]
      have h2 : (ψ ⟨_, hk⟩ i : ℝ) ≤ ⌈C⌉ := by
        rw [hval]; linarith [neg_abs_le (h i l)]
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    exact Set.mem_mul.2 ⟨l, hl, _, ⟨⟨_, hk⟩, ⟨fun i ↦ (hcoord i).1, fun i ↦ (hcoord i).2⟩, rfl⟩,
      mul_inv_cancel_left l x⟩
  · refine (hfin.image ((↑) : p.ker → E)).subset fun x ⟨hxK, hxk⟩ ↦ ⟨⟨x, hxk⟩, ?_, rfl⟩
    funext i
    have := hhd i ⟨x, hxk⟩
    rw [hxK i] at this
    exact_mod_cast this.symm

end TopComb.SemisimpleCover
