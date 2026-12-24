module

public import TopComb.CechBorel.ProjectiveDehomogenize
public import TopComb.CechBorel.Localization
public import TopComb.Cech.SmithGysinRank

/-!
# An inequality for the ranks of the fixed set in degrees of equal parity

Let `p` be an odd prime, let `G` have order `p` and act on the finitistic space `X` with fixed set
`F`, and let `A ⊆ X` be closed and invariant. If `(X, A)` is totally nonhomologous to zero mod `p`,
then `∑ᵢ rk Ȟ^{k+2i}(F, F ∩ A; ℤ_p) ≤ ∑ᵢ rk Ȟ^{k+2i}(X, A; ℤ_p)`
(`TopComb.CechBorel.tsum_rank_fixed_le`; Bredon, *Introduction to Compact Transformation Groups*,
Academic Press, 1972, Theorem VII.2.1, p. 375).

In a degree `N` with `N − k` even that exceeds the degrees of `Ȟ^*(X, A)`, the group
`Ȟᴺ_G(X, A)` is the sum of the groups `w_{N−i} · Ȟⁱ(X, A)`, and similarly for `F`; the restriction
to `F` is onto. The groups with `i < k` or `i − k` odd have no component in the groups for `F` with
`i ≥ k` and `i − k` even: classes of degree `i` have components of degrees at most `i`, and
`w_{N−i} w_{i−j} = 0` if `N − i` and `i − j` are odd.
-/

@[expose] public section

noncomputable section

open CategoryTheory DirectSum TopComb.Smith
open scoped Pointwise

universe u

namespace TopComb.CechBorel

section Algebra

/-- **Ranks of a block of a surjective map**: if `f : ∏ Vᵢ → ∏ Wⱼ` is onto and the elements of `Vᵢ`,
`i ∉ S`, have no components in `Wⱼ` for `j ∈ S`, then `∑_S rk Wⱼ ≤ ∑_S rk Vᵢ`. -/
theorem sum_finrank_le_of_surjective {k ι : Type*} [Field k] [Fintype ι] {V W : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, AddCommGroup (W i)]
    [∀ i, Module k (W i)] [∀ i, FiniteDimensional k (V i)] (f : (∀ i, V i) →ₗ[k] ∀ i, W i)
    (hf : Function.Surjective f) (S : Finset ι) (hS : ∀ i ∉ S, ∀ j ∈ S, ∀ v : ∀ i, V i,
      (∀ j ≠ i, v j = 0) → f v j = 0) :
    (∀ j ∈ S, FiniteDimensional k (W j)) ∧
      ∑ j ∈ S, Module.finrank k (W j) ≤ ∑ i ∈ S, Module.finrank k (V i) := by
  classical
  let e : (∀ i : S, V i) →ₗ[k] ∀ i, V i :=
    LinearMap.pi fun i => if h : i ∈ S then
      (LinearMap.proj (⟨i, h⟩ : S) : (∀ i : S, V i) →ₗ[k] V i) else 0
  have he : ∀ (x : ∀ i : S, V i) i (h : i ∈ S), e x i = x ⟨i, h⟩ := fun x i h => by
    simp only [e, LinearMap.pi_apply, dite_eq_left h, LinearMap.proj_apply]
  have he' : ∀ (x : ∀ i : S, V i) i, i ∉ S → e x i = 0 := fun x i h => by
    simp only [e, LinearMap.pi_apply, dite_eq_right h, LinearMap.zero_apply]
  let q : (∀ i, W i) →ₗ[k] ∀ j : S, W j := LinearMap.pi fun j => LinearMap.proj j.1
  have hq : ∀ y : ∀ j : S, W j, ∃ z, q z = y := fun y =>
    ⟨fun j => if h : j ∈ S then y ⟨j, h⟩ else 0, funext fun j => dite_eq_left j.2⟩
  have hsurj : Function.Surjective (q ∘ₗ f ∘ₗ e) := by
    intro y
    obtain ⟨z, rfl⟩ := hq y
    obtain ⟨v, rfl⟩ := hf z
    refine ⟨fun i => v i, funext fun j => ?_⟩
    have hv : v = e (fun i => v i) + ∑ i ∈ Sᶜ, Pi.single i (v i) := by
      funext i
      rw [Pi.add_apply, Finset.sum_apply]
      by_cases hi : i ∈ S
      · rw [he _ i hi, Finset.sum_eq_zero, add_zero]
        intro j hj
        exact Pi.single_eq_of_ne (fun h => Finset.mem_compl.1 hj (by rwa [← h])) _
      · rw [he' _ i hi, zero_add, Finset.sum_eq_single i, Pi.single_eq_same]
        · exact fun j _ hj => Pi.single_eq_of_ne hj.symm _
        · exact fun h => absurd (Finset.mem_compl.2 hi) h
    change f (e _) j = f v j
    conv_rhs => rw [hv]
    rw [map_add, map_sum, Pi.add_apply, Finset.sum_apply, Finset.sum_eq_zero, add_zero]
    exact fun i hi => hS i (Finset.mem_compl.1 hi) j j.2 _ fun l hl => Pi.single_eq_of_ne hl _
  have hfin : FiniteDimensional k (∀ j : S, W j) := Module.Finite.of_surjective _ hsurj
  have hfinW : ∀ j : S, FiniteDimensional k (W j) := fun j =>
    Module.Finite.of_surjective (LinearMap.proj j : (∀ j : S, W j) →ₗ[k] W j)
      fun w => ⟨Pi.single (M := fun j : S => W j) j w,
        Pi.single_eq_same (M := fun j : S => W j) j w⟩
  refine ⟨fun j hj => hfinW ⟨j, hj⟩, ?_⟩
  have h := LinearMap.finrank_le_finrank_of_surjective hsurj
  rwa [Module.finrank_pi_fintype, Module.finrank_pi_fintype,
    Finset.sum_coe_sort S fun j => Module.finrank k (W j),
    Finset.sum_coe_sort S fun j => Module.finrank k (V j)] at h

end Algebra

section Trivial

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] (W : ClassifyingGenerators.{u} p G)
  {F : Type u} [TopologicalSpace F] [T2Space F] [MulAction G F] (hG : Nat.card G = p)
  (hF : ∀ (g : G) (x : F), g • x = x) (A : Set F)

open Classical in
/-- **The product with `w_c`** in the coordinates of the trivial action: the component `w_{i−j} · y`
goes to `w_{c+i−j} · y` if `p = 2` or `c` or `i − j` is even, and to zero otherwise. -/
theorem act_trivialEquiv {c i n : ℕ} (h : c + i = n)
    (y : ∀ j : Fin (i + 1), Cech.cohomology PUnit.{1} F A (Fp.{u} p) j) :
    act Set.univ A (trivialCoeff G (Fp.{u} p)) h (W.w c) (trivialEquiv W hG hF A i y) =
      trivialEquiv W hG hF A n fun j =>
        if hj : (j : ℕ) < i + 1 ∧ (p = 2 ∨ Even c ∨ Even (i - j)) then y ⟨j, hj.1⟩ else 0 := by
  rw [trivialEquiv_apply, trivialEquiv_apply, map_sum]
  refine Fintype.sum_of_injective (fun j : Fin (i + 1) => (⟨j, by omega⟩ : Fin (n + 1)))
    (fun j j' h => Fin.ext (Fin.mk.inj_iff.1 h)) _ _ (fun j hj => ?_) fun j => ?_
  · have : ¬ ((j : ℕ) < i + 1 ∧ (p = 2 ∨ Even c ∨ Even (i - j))) := fun hj' =>
      hj ⟨⟨j, hj'.1⟩, rfl⟩
    rw [dite_eq_right this, map_zero, map_zero]
  · rw [act_act (m := n - j) _ h (by omega) (by omega)]
    by_cases hj : p = 2 ∨ Even c ∨ Even (i - j)
    · rw [W.mul (by omega) hj, dite_eq_left ⟨j.2, hj⟩]
    · rw [not_or, not_or, Nat.not_even_iff_odd, Nat.not_even_iff_odd] at hj
      rw [W.mul_odd _ hj.1 hj.2.1 hj.2.2, dite_eq_right, map_zero, map_zero, map_zero,
        LinearMap.zero_apply]
      rintro ⟨_, h' | h' | h'⟩
      · exact hj.1 h'
      · exact Nat.not_even_iff_odd.2 hj.2.1 h'
      · exact Nat.not_even_iff_odd.2 hj.2.2 h'

end Trivial

section Fixed

variable (p : ℕ) [Fact p.Prime] {G : Type} [Group G] (hG : Nat.card G = p) {X : Type u}
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousConstSMul G X] (A : Set X)

/-- The restriction `Ȟⁿ_G(X, A; ℤ_p) → Ȟⁿ_G(F, F ∩ A; ℤ_p)` to the fixed set as a space. -/
def toFixedSub (n : ℕ) :
    HG p G A n →ₗ[ZMod p] HG p G (Subtype.val ⁻¹' A : Set (fixedSub G X)) n :=
  (cohomologyInMap (X := fixedSub G X) (Y := X) (MonoidHom.id G) (f := Subtype.val)
    continuous_subtype_val (fun _ _ => rfl) (Set.subset_univ _) subset_rfl
      (CoeffHom.id (trivialCoeff G (Fp.{u} p))) n).hom

omit [T2Space X] [ContinuousConstSMul G X] in
/-- The restriction to the fixed set is linear over `H^*(BG; ℤ_p)`. -/
theorem toFixedSub_act {q r n : ℕ} (h : q + r = n) (a : HBG.{u} p G q) (x : HG p G A r) :
    toFixedSub p A n (act Set.univ A (trivialCoeff G (Fp.{u} p)) h a x) =
      act Set.univ (Subtype.val ⁻¹' A : Set (fixedSub G X)) (trivialCoeff G (Fp.{u} p)) h a
        (toFixedSub p A r x) :=
  cohomologyInMap_act _ _ _ _ _ h a x

include hG in
/-- The restriction to the fixed set formed as a `G`-space is bijective if and only if `toFixed` is.
-/
theorem bijective_toFixedSub_iff (n : ℕ) : Function.Bijective (toFixedSub (G := G) p A n) ↔
    Function.Bijective (toFixed (G := G) p A n).hom := by
  have := finite_of_card hG
  have key : ∀ (B : Set (fixedSub G X)) (hB : B = Subtype.val ⁻¹' (A ∩ MulAction.fixedPoints G X))
      (hB' : B ⊆ Subtype.val ⁻¹' A), Function.Bijective
      (cohomologyInMap (X := fixedSub G X) (Y := X) (MonoidHom.id G) (f := Subtype.val)
        continuous_subtype_val (fun _ _ => rfl)
        (A := Set.univ) (A' := Set.univ) (Set.subset_univ _) hB'
          (CoeffHom.id (trivialCoeff G (Fp.{u} p))) n).hom ↔
      Function.Bijective (toFixed (G := G) p A n).hom := by
    rintro _ rfl hB'
    have e₁ : (fixedIso p A n).hom = cohomologyInMap (X := fixedSub G X) (Y := X) (MonoidHom.id G)
        (f := Subtype.val) continuous_subtype_val (fun _ _ => rfl) (A := Set.univ)
        (A' := MulAction.fixedPoints G X) (fun a _ => a.2) subset_rfl (CoeffHom.id _) n := rfl
    have e₂ : toFixed (G := G) p A n = cohomologyInMap (X := X) (Y := X) (MonoidHom.id G) (f := id)
        continuous_id (fun _ _ => rfl) (Set.subset_univ _) Set.inter_subset_left
        (CoeffHom.id _) n := (cohomologyInMap_eq_restrict _ _).symm
    have e : cohomologyInMap (X := fixedSub G X) (Y := X) (MonoidHom.id G) (f := Subtype.val)
        continuous_subtype_val (fun _ _ => rfl) (A := Set.univ) (A' := Set.univ)
        (Set.subset_univ _) hB' (CoeffHom.id (trivialCoeff G (Fp.{u} p))) n =
          toFixed p A n ≫ (fixedIso p A n).hom := by
      rw [e₁, e₂]
      exact cohomologyInMap_comp (α := MonoidHom.id G) (β := MonoidHom.id G)
        (f := (Subtype.val : fixedSub G X → X)) (f' := id) (A := Set.univ)
        (A' := MulAction.fixedPoints G X) (A'' := Set.univ)
        (B' := A ∩ MulAction.fixedPoints G X) (B'' := A) continuous_subtype_val (fun _ _ => rfl)
        continuous_id (fun _ _ => rfl) continuous_subtype_val (fun _ _ => rfl) (fun a _ => a.2)
        subset_rfl (Set.subset_univ _) Set.inter_subset_left (Set.subset_univ _) hB'
        (CoeffHom.id (trivialCoeff G (Fp.{u} p))) (CoeffHom.id (trivialCoeff G (Fp.{u} p))) n
    rw [e, ModuleCat.hom_comp, LinearMap.coe_comp]
    exact Function.Bijective.of_comp_iff' ((ConcreteCategory.isIso_iff_bijective
      (fixedIso p A n).hom).1 inferInstance) _
  refine key _ (Set.ext fun x => ⟨fun h => ⟨h, x.2⟩, fun h => h.1⟩) subset_rfl

end Fixed

section Main

variable (p : ℕ) [Fact p.Prime] {G : Type} [Group G] (hG : Nat.card G = p) {X : Type u}
  [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [MulAction G X] [ContinuousConstSMul G X]
  (A : Set X)

omit [T2Space X] [ParacompactSpace X] [ContinuousConstSMul G X] in
/-- **Linear lifts of the classes of the fibre** for a pair that is totally nonhomologous to
zero. -/
theorem exists_lifts (hT : TotallyNonhomologous (G := G) p A) :
    ∃ l : ∀ i, Cech.cohomology PUnit.{1} X A (Fp.{u} p) i →ₗ[ZMod p] HG p G A i,
      ∀ i x, (toCech (G := G) A (Fp.{u} p) i).hom (l i x) = x := by
  have (i : ℕ) : Module.Projective (ZMod p) (Cech.cohomology PUnit.{1} X A (Fp.{u} p) i) :=
    Module.Projective.of_basis (Module.Basis.ofVectorSpace (ZMod p) _)
  choose l hl using fun i => LinearMap.exists_rightInverse_of_surjective
    (toCech (G := G) A (Fp.{u} p) i).hom (LinearMap.range_eq_top.2 (hT i))
  exact ⟨l, fun i x => LinearMap.congr_fun (hl i) x⟩

include hG in
/-- **The inequality in one degree** `N = k + 2M` that exceeds the degrees of `Ȟ^*(X, A)`. -/
theorem sum_finrank_fixed_le (hp : p ≠ 2) (hA : IsClosed A) (hA' : ∀ g : G, g • A ⊆ A)
    (hX : Cech.Finitistic X) (hT : TotallyNonhomologous (G := G) p A) (m : ℕ)
    (hm : ∀ i > m, Subsingleton (Cech.cohomology PUnit.{1} X A (Fp.{u} p) i))
    [∀ i, FiniteDimensional (ZMod p) (Cech.cohomology PUnit.{1} X A (Fp.{u} p) i)] (k M : ℕ)
    (hM : m < k + 2 * M) :
    (∀ i ≤ M, FiniteDimensional (ZMod p) (Cech.cohomology PUnit.{1}
        (fixedSub G X) (Subtype.val ⁻¹' A) (Fp.{u} p) (k + 2 * i))) ∧
      ∑ i ∈ Finset.range (M + 1), Module.finrank (ZMod p) (Cech.cohomology PUnit.{1}
        (fixedSub G X) (Subtype.val ⁻¹' A) (Fp.{u} p) (k + 2 * i)) ≤
      ∑ i ∈ Finset.range (M + 1), Module.finrank (ZMod p)
        (Cech.cohomology PUnit.{1} X A (Fp.{u} p) (k + 2 * i)) := by
  obtain ⟨N, hN⟩ : ∃ N, N = k + 2 * M := ⟨_, rfl⟩
  rw [← hN] at hM
  obtain ⟨W⟩ := nonempty_classifyingGenerators.{u} p hG
  obtain ⟨l, hl⟩ := exists_lifts p A hT
  let L : (∀ i : Fin (N + 1), Cech.cohomology PUnit.{1} X A (Fp.{u} p) i) →ₗ[ZMod p] HG p G A N :=
    ∑ i : Fin (N + 1), act Set.univ A (trivialCoeff G (Fp.{u} p))
      (Nat.sub_add_cancel (Nat.lt_succ_iff.1 i.2)) (W.w (N - i)) ∘ₗ l i ∘ₗ LinearMap.proj i
  have hL : ∀ x, L x = ∑ i : Fin (N + 1), act Set.univ A (trivialCoeff G (Fp.{u} p))
      (Nat.sub_add_cancel (Nat.lt_succ_iff.1 i.2)) (W.w (N - i)) (l i (x i)) := fun x => by
    simp only [L, LinearMap.sum_apply]
    rfl
  have hLs : Function.Surjective L :=
    ((congrArg Function.Bijective (funext fun x => (hL x).symm)).mp
      (bijective_of_lifts p A hG l hl hA' W.w W.ne_zero N)).2
  have hjs := ((bijective_toFixedSub_iff p hG A N).2
    (bijective_toFixed p hG A hA hA' m hm hX N hM)).2
  let e := trivialEquiv W hG (fixedSub_smul (G := G) (X := X)) (Subtype.val ⁻¹' A) N
  let S : Finset (Fin (N + 1)) := {j | k ≤ (j : ℕ) ∧ Even ((j : ℕ) + k)}
  have hS : ∀ f : ℕ → ℕ, ∑ j ∈ S, f j = ∑ i ∈ Finset.range (M + 1), f (k + 2 * i) := fun f => by
    refine Finset.sum_bij' (fun j _ => ((j : ℕ) - k) / 2)
      (fun i hi => (⟨k + 2 * i, by have := Finset.mem_range.1 hi; omega⟩ : Fin (N + 1)))
      (fun j hj => ?_) (fun i hi => ?_) (fun j hj => ?_) (fun i hi => ?_) fun j hj => ?_
    · have := j.2
      exact Finset.mem_range.2 (by omega)
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.le_add_right _ _, by
        rw [Nat.even_iff]; change (k + 2 * i + k) % 2 = 0; omega⟩
    · obtain ⟨-, h₁, h₂⟩ := Finset.mem_filter.1 hj
      rw [Nat.even_iff] at h₂
      exact Fin.ext (by change k + 2 * (((j : ℕ) - k) / 2) = j; omega)
    · change (k + 2 * i - k) / 2 = i
      omega
    · obtain ⟨-, h₁, h₂⟩ := Finset.mem_filter.1 hj
      rw [Nat.even_iff] at h₂
      exact congrArg f (by omega)
  let f := e.symm.toLinearMap ∘ₗ toFixedSub p A N ∘ₗ L
  have hblock : ∀ i ∉ S, ∀ j ∈ S, ∀ v : (∀ i : Fin (N + 1), Cech.cohomology PUnit.{1} X A
      (Fp.{u} p) i), (∀ j ≠ i, v j = 0) → f v j = 0 := by
    intro i hi j hj v hv
    have hi' : ¬ (k ≤ (i : ℕ) ∧ Even (i + k)) := fun h =>
      hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    obtain ⟨-, hkj, hjk⟩ := Finset.mem_filter.1 hj
    have h1 : L v = act Set.univ A (trivialCoeff G (Fp.{u} p))
        (Nat.sub_add_cancel (Nat.lt_succ_iff.1 i.2)) (W.w (N - i)) (l i (v i)) := by
      rw [hL, Finset.sum_eq_single i]
      · exact fun i' _ hi' => by rw [hv i' hi', map_zero, map_zero]
      · exact fun h => absurd (Finset.mem_univ i) h
    obtain ⟨y, hy⟩ := (trivialEquiv W hG (fixedSub_smul (G := G) (X := X)) (Subtype.val ⁻¹' A)
      i).surjective (toFixedSub p A i (l i (v i)))
    change e.symm (toFixedSub p A N (L v)) j = 0
    rw [h1, toFixedSub_act, ← hy, act_trivialEquiv, LinearEquiv.symm_apply_apply,
      dite_eq_right]
    have h2 := i.2
    rw [not_and] at hi'
    rintro ⟨hji, h | h | h⟩
    · exact hp h
    · have h3 := hi' (by omega)
      rw [Nat.even_iff] at h h3 hjk
      omega
    · have h3 := hi' (by omega)
      rw [Nat.even_iff] at h h3 hjk
      omega
  obtain ⟨h₁, h₂⟩ := sum_finrank_le_of_surjective
    f
    (e.symm.surjective.comp (hjs.comp hLs)) S hblock
  refine ⟨fun i hi => h₁ ⟨k + 2 * i, by omega⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _,
    Nat.le_add_right _ _, by rw [Nat.even_iff]; change (k + 2 * i + k) % 2 = 0; omega⟩), ?_⟩
  rwa [hS fun j => Module.finrank (ZMod p) (Cech.cohomology PUnit.{1} (fixedSub G X)
      (Subtype.val ⁻¹' A) (Fp.{u} p) j), hS fun j => Module.finrank (ZMod p)
        (Cech.cohomology PUnit.{1} X A (Fp.{u} p) j)] at h₂

include hG in
/-- **The inequality for the ranks in degrees of equal parity** (Bredon, *Introduction to Compact
Transformation Groups*, Theorem VII.2.1, p. 375). Let `p` be an odd prime, let `G` have order `p`
and act on the finitistic space `X`, and let `A ⊆ X` be closed and invariant. If
`∑ᵢ rk Ȟⁱ(X, A; ℤ_p) < ∞` and `(X, A)` is totally nonhomologous to zero mod `p`, then
`∑ᵢ rk Ȟ^{k+2i}(F, F ∩ A; ℤ_p) ≤ ∑ᵢ rk Ȟ^{k+2i}(X, A; ℤ_p)` for every `k`. -/
theorem tsum_rank_fixed_le (hp : p ≠ 2) (hA : IsClosed A) (hA' : ∀ g : G, g • A ⊆ A)
    (hX : Cech.Finitistic X) (hT : TotallyNonhomologous (G := G) p A)
    (hfin : ∑' i, rankENat (ZMod p) (Cech.cohomology PUnit.{1} X A (Fp.{u} p) i) < ⊤) (k : ℕ) :
    ∑' i, rankENat (ZMod p) (Cech.cohomology PUnit.{1} (MulAction.fixedPoints G X)
        (Subtype.val ⁻¹' A) (Fp.{u} p) (k + 2 * i)) ≤
      ∑' i, rankENat (ZMod p) (Cech.cohomology PUnit.{1} X A (Fp.{u} p) (k + 2 * i)) := by
  have hfd : ∀ i, FiniteDimensional (ZMod p) (Cech.cohomology PUnit.{1} X A (Fp.{u} p) i) :=
    fun i => finiteDimensional_of_rankENat_lt_top ((le_tsum (fun j => rankENat (ZMod p)
      (Cech.cohomology PUnit.{1} X A (Fp.{u} p) j)) i).trans_lt hfin)
  obtain ⟨m, hm⟩ := exists_forall_ge_eq_zero_of_tsum_lt_top hfin
  have hm' : ∀ i > m, Subsingleton (Cech.cohomology PUnit.{1} X A (Fp.{u} p) i) := fun i hi => by
    have h := hm i hi.le
    rw [rankENat_eq_finrank, Nat.cast_eq_zero] at h
    exact Module.finrank_zero_iff.1 h
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  obtain ⟨M, hM⟩ : ∃ M, s ⊆ Finset.range (M + 1) ∧ m < k + 2 * M := by
    refine ⟨s.sup id + m + 1, fun i hi => Finset.mem_range.2 ?_, by omega⟩
    have := Finset.le_sup (f := id) hi
    rw [id] at this
    omega
  obtain ⟨h₁, h₂⟩ := sum_finrank_fixed_le p hG A hp hA hA' hX hT m hm' k M hM.2
  refine (Finset.sum_le_sum_of_subset hM.1).trans ?_
  refine le_trans ?_ (sum_le_tsum (Finset.range (M + 1)))
  have e₁ : ∀ i ∈ Finset.range (M + 1), rankENat (ZMod p) (Cech.cohomology PUnit.{1}
      (MulAction.fixedPoints G X) (Subtype.val ⁻¹' A) (Fp.{u} p) (k + 2 * i)) =
        (Module.finrank (ZMod p) (Cech.cohomology PUnit.{1} (fixedSub G X) (Subtype.val ⁻¹' A)
          (Fp.{u} p) (k + 2 * i)) : ℕ∞) := fun i hi =>
    @rankENat_eq_finrank (ZMod p) _ (Cech.cohomology PUnit.{1} (fixedSub G X)
      (Subtype.val ⁻¹' A) (Fp.{u} p) (k + 2 * i)) _ _
        (h₁ i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
  rw [Finset.sum_congr rfl e₁, Finset.sum_congr rfl fun i _ => rankENat_eq_finrank]
  exact_mod_cast h₂

include hG in
/-- **Vanishing in odd degrees** (Bredon, *Introduction to Compact Transformation Groups*, Theorem
VII.2.1, p. 375, the last statement): in the situation of `tsum_rank_fixed_le`, if
`Ȟ^*(X, A; ℤ_p)` vanishes in odd degrees, then so does `Ȟ^*(F, F ∩ A; ℤ_p)`. -/
theorem subsingleton_fixed_of_odd (hp : p ≠ 2) (hA : IsClosed A) (hA' : ∀ g : G, g • A ⊆ A)
    (hX : Cech.Finitistic X) (hT : TotallyNonhomologous (G := G) p A)
    (hfin : ∑' i, rankENat (ZMod p) (Cech.cohomology PUnit.{1} X A (Fp.{u} p) i) < ⊤)
    (hodd : ∀ i, Odd i → Subsingleton (Cech.cohomology PUnit.{1} X A (Fp.{u} p) i)) (j : ℕ)
    (hj : Odd j) : Subsingleton (Cech.cohomology PUnit.{1} (MulAction.fixedPoints G X)
      (Subtype.val ⁻¹' A) (Fp.{u} p) j) := by
  have h := tsum_rank_fixed_le p hG A hp hA hA' hX hT hfin j
  have h0 : ∑' i, rankENat (ZMod p) (Cech.cohomology PUnit.{1} X A (Fp.{u} p) (j + 2 * i)) = 0 := by
    refine tsum_eq_zero_iff.2 fun i => ?_
    have := hodd (j + 2 * i) (hj.add_even (even_two_mul i))
    exact rankENat_eq_zero
  have h1 := nonpos_iff_eq_zero.1 ((le_tsum (fun i => rankENat (ZMod p) (Cech.cohomology PUnit.{1}
    (MulAction.fixedPoints G X) (Subtype.val ⁻¹' A) (Fp.{u} p) (j + 2 * i))) 0).trans
      (h.trans h0.le))
  exact rank_zero_iff.1 (Cardinal.toENat_eq_zero.1 h1)

end Main

end TopComb.CechBorel
