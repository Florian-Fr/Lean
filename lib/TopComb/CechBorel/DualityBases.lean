module

public import TopComb.CechBorel.ProjectiveComponents

/-!
# Homogeneous bases of cohomology rings

* `finrank_of_homogeneous_basis`: if a graded vector space `⨁ᵢ Vᵢ` has a finite basis of homogeneous
  elements, the dimension of `Vᵢ` is the number of basis elements of degree `i`;
* `bijective_of_homogeneous`: linearly independent families of the right cardinality are bases;
* `Cech.IsCohomologySphereProduct k X n m`: the ring `Ȟ^*(X; k)` is, as a graded ring, the
  cohomology ring of the product `Sⁿ × Sᵐ` of two spheres;
* `Cech.IsCohomologyProjectiveSum k X q`: the ring `Ȟ^*(X; k)` is, as a graded ring, the cohomology
  ring of the connected sum `P²(q) # −P²(q)` (Bredon, *Introduction to Compact Transformation
  Groups*, Theorem VII.8.1, p. 410).
-/

@[expose] public section

noncomputable section

open Module

universe u

namespace TopComb

section Graded

variable {k : Type*} [Field k] {V : ℕ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  {ι : Type} [Fintype ι] {x : ι → DirectSum ℕ V} {d : ι → ℕ}
  (hx : ∀ j, degreePart k V (d j) (x j) = x j)

include hx in
theorem degreePart_sum_homogeneous (c : ι → k) (i : ℕ) :
    degreePart k V i (∑ j, c j • x j) = ∑ j, (if d j = i then c j else 0) • x j := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]
  split_ifs with h
  · rw [← h, hx]
  · rw [← hx j, degreePart_degreePart_ne (Ne.symm h), smul_zero, zero_smul]

variable (hb : Function.Bijective fun c : ι → k => ∑ j, c j • x j)

include hx hb in
/-- The coefficients of a homogeneous element of degree `i` vanish on the basis elements of other
degrees. -/
theorem coeff_eq_zero_of_ne {i : ℕ} (v : V i) {c : ι → k}
    (h : ∑ j, c j • x j = DirectSum.of V i v) {j : ι} (hj : d j ≠ i) : c j = 0 := by
  have e := congrArg (degreePart k V i) h
  rw [degreePart_of_same, ← h, degreePart_sum_homogeneous hx] at e
  exact (congrFun (hb.1 e) j).symm.trans (ite_eq_right hj)

include hx hb in
/-- **Dimensions from a homogeneous basis**: if `⨁ᵢ Vᵢ` has a finite basis of homogeneous elements,
the dimension of `Vᵢ` is the number of basis elements of degree `i`. -/
theorem finrank_of_homogeneous_basis (i : ℕ) : FiniteDimensional k (V i) ∧
    finrank k (V i) = ∑ j, if d j = i then 1 else 0 := by
  classical
  let f : (ι → k) →ₗ[k] DirectSum ℕ V := Fintype.linearCombination k x
  let e := LinearEquiv.ofBijective f hb
  have hfin : FiniteDimensional k (DirectSum ℕ V) := Module.Finite.equiv e
  have hV : FiniteDimensional k (V i) := finiteDimensional_degree i
  refine ⟨hV, ?_⟩
  let ψ : ({j // d j = i} → k) →ₗ[k] V i := DirectSum.component k ℕ V i ∘ₗ f ∘ₗ
    Function.ExtendByZero.linearMap k k (Subtype.val : {j // d j = i} → ι)
  have hψ : ∀ c, DirectSum.of V i (ψ c) =
      f (Function.ExtendByZero.linearMap k k (Subtype.val : {j // d j = i} → ι) c) := fun c => by
    refine (degreePart_sum_homogeneous hx _ i).trans (Finset.sum_congr rfl fun j _ => ?_)
    split_ifs with h
    · rfl
    · refine congrArg (· • x j) ?_
      rw [Function.ExtendByZero.linearMap_apply, Function.extend_apply', Pi.zero_apply]
      rintro ⟨⟨j', hj'⟩, rfl⟩
      exact h hj'
  have hbij : Function.Bijective ψ := by
    refine ⟨fun c c' h => ?_, fun v => ?_⟩
    · have h₁ := e.injective ((hψ c).symm.trans ((congrArg _ h).trans (hψ c')))
      funext j
      have h₂ := congrFun h₁ j.1
      rwa [Function.ExtendByZero.linearMap_apply, Function.ExtendByZero.linearMap_apply,
        Subtype.val_injective.extend_apply, Subtype.val_injective.extend_apply] at h₂
    · obtain ⟨c, hc⟩ := hb.2 (DirectSum.of V i v)
      refine ⟨fun j => c j.1, DirectSum.of_injective i ((hψ _).trans (Eq.trans ?_ hc))⟩
      refine Finset.sum_congr rfl fun j _ => congrArg (· • x j) ?_
      rw [Function.ExtendByZero.linearMap_apply]
      by_cases h : d j = i
      · exact Subtype.val_injective.extend_apply (fun j => c j.1) 0 (⟨j, h⟩ : {j // d j = i})
      · rw [Function.extend_apply', Pi.zero_apply, coeff_eq_zero_of_ne hx hb v hc h]
        rintro ⟨⟨j', hj'⟩, rfl⟩
        exact h hj'
  rw [← (LinearEquiv.ofBijective ψ hbij).finrank_eq, finrank_fintype_fun_eq_card,
    Fintype.card_subtype, Finset.card_filter]

include hb in
omit hx in
/-- **Generation from a homogeneous basis**: if the elements `eⱼ ∈ V_{dⱼ}` form a basis of `⨁ᵢ Vᵢ`
and the subspaces `Qᵢ ⊆ Vᵢ` contain all `eⱼ`, then `Qᵢ = Vᵢ`. -/
theorem mem_of_homogeneous_basis (Q : ∀ i, Submodule k (V i))
    (hQ : ∀ j, ∃ e ∈ Q (d j), x j = DirectSum.of V (d j) e) {i : ℕ} (v : V i) : v ∈ Q i := by
  choose e hQ he using hQ
  obtain ⟨c, hc⟩ := hb.2 (DirectSum.of V i v)
  have h := congrArg (DirectSum.component k ℕ V i) hc
  have e₁ : DirectSum.component k ℕ V i (DirectSum.of V i v) = v := DirectSum.of_eq_same i v
  rw [e₁, map_sum] at h
  rw [← h]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smul, he]
  refine Submodule.smul_mem _ _ ?_
  by_cases hj : d j = i
  · subst hj
    have e₂ : DirectSum.component k ℕ V (d j) (DirectSum.of V (d j) (e j)) = e j :=
      DirectSum.of_eq_same _ _
    rw [e₂]
    exact hQ j
  · have e₂ : DirectSum.component k ℕ V i (DirectSum.of V (d j) (e j)) = 0 :=
      DirectSum.of_eq_of_ne _ _ _ (Ne.symm hj)
    rw [e₂]
    exact zero_mem _

/-- **Independent families of the right cardinality are bases.** -/
theorem bijective_of_homogeneous {N : ℕ} (hN : ∀ i > N, Subsingleton (V i))
    [∀ i, FiniteDimensional k (V i)]
    (hs : ∑ i ∈ Finset.range (N + 1), finrank k (V i) = Fintype.card ι)
    (hi : ∀ c : ι → k, ∑ j, c j • x j = 0 → c = 0) :
    Function.Bijective fun c : ι → k => ∑ j, c j • x j := by
  have hN' : ∀ i ≥ N + 1, Subsingleton (V i) := fun i hi => hN i hi
  have := finiteDimensional_of_bounded (k := k) hN'
  have h₁ : Function.Injective (Fintype.linearCombination k x) :=
    (injective_iff_map_eq_zero _).2 hi
  refine ⟨h₁, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 h₁⟩
  rw [finrank_fintype_fun_eq_card, finrank_eq_sum_of_bounded (k := k) hN', hs]

end Graded

section Dimensions

/-- A function with sum one is concentrated in one point. -/
theorem exists_eq_ite_of_sum_eq_one {h : ℕ → ℕ} {N : ℕ} (hN : ∀ i > N, h i = 0)
    (hs : ∑ i ∈ Finset.range (N + 1), h i = 1) : ∃ q ≤ N, ∀ i, h i = if i = q then 1 else 0 := by
  obtain ⟨q, hq, h0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega :
    ∑ i ∈ Finset.range (N + 1), h i ≠ 0)
  have hs' := Finset.sum_erase_add _ h hq
  have h1 : h q = 1 := by omega
  have h2 : ∑ i ∈ (Finset.range (N + 1)).erase q, h i = 0 := by omega
  refine ⟨q, Nat.lt_succ_iff.1 (Finset.mem_range.1 hq), fun i => ?_⟩
  split_ifs with hi
  · rw [hi, h1]
  · by_cases hiN : i ≤ N
    · exact Finset.sum_eq_zero_iff.1 h2 i (Finset.mem_erase.2 ⟨hi, Finset.mem_range.2 (by omega)⟩)
    · exact hN i (not_le.1 hiN)

/-- A function with sum `s + 1` that does not vanish at `q` is the sum of the indicator function of
`q` and a function with sum `s`. -/
theorem exists_eq_add_ite {h : ℕ → ℕ} {N s q : ℕ} (hq : q ≤ N) (h0 : h q ≠ 0)
    (hN : ∀ i > N, h i = 0) (hs : ∑ i ∈ Finset.range (N + 1), h i = s + 1) :
    ∃ h' : ℕ → ℕ, (∀ i, h i = h' i + if i = q then 1 else 0) ∧ (∀ i > N, h' i = 0) ∧
      ∑ i ∈ Finset.range (N + 1), h' i = s := by
  refine ⟨fun i => h i - if i = q then 1 else 0, fun i => ?_, fun i hi => ?_, ?_⟩
  · dsimp only
    split_ifs with hi
    · rw [hi]
      omega
    · rfl
  · dsimp only
    rw [hN i hi, Nat.zero_sub]
  · have hq' : q ∈ Finset.range (N + 1) := Finset.mem_range.2 (by omega)
    have e₁ := Finset.sum_erase_add _ h hq'
    have e₂ := Finset.sum_erase_add _ (fun i => h i - if i = q then 1 else 0) hq'
    have e₃ : ∑ i ∈ (Finset.range (N + 1)).erase q, (h i - if i = q then 1 else 0) =
        ∑ i ∈ (Finset.range (N + 1)).erase q, h i := Finset.sum_congr rfl fun i hi => by
      rw [ite_eq_right (Finset.ne_of_mem_erase hi), Nat.sub_zero]
    simp only [ite_true] at e₂
    dsimp only
    omega

end Dimensions

namespace Cech

variable (k : Type) [Field k] (X : Type u) [TopologicalSpace X]

/-- **Cohomology products of two spheres**: the Čech cohomology ring of `X` with coefficients in `k`
is, as a graded ring, that of `Sⁿ × Sᵐ`. That is, there are classes `a` of degree `n` and `b` of
degree `m` such that `1, a, b, a b` is a basis, with `a² = 0` for `n > 0` and `a² = a` for `n = 0`,
and the same for `b`. For `k = ℤ_p` this is `X ∼_p Sⁿ × Sᵐ` (Bredon, *Introduction to Compact
Transformation Groups*, Section VII.8, p. 410). -/
def IsCohomologySphereProduct (n m : ℕ) : Prop :=
  ∃ (a : CohomologyGroup k X n) (b : CohomologyGroup k X m),
    (Function.Bijective fun c : Fin 4 → k =>
      ∑ j, c j • (![1, DirectSum.of (CohomologyGroup k X) n a,
        DirectSum.of (CohomologyGroup k X) m b,
        DirectSum.of (CohomologyGroup k X) n a * DirectSum.of (CohomologyGroup k X) m b] :
          Fin 4 → CohomologyRing k X) j) ∧
    DirectSum.of (CohomologyGroup k X) n a * DirectSum.of (CohomologyGroup k X) n a =
      (if n = 0 then DirectSum.of (CohomologyGroup k X) n a else 0) ∧
    DirectSum.of (CohomologyGroup k X) m b * DirectSum.of (CohomologyGroup k X) m b =
      if m = 0 then DirectSum.of (CohomologyGroup k X) m b else 0

variable {k X} in
/-- The classes `1, a, b, a b` of a cohomology product of two spheres generate the cohomology
groups. -/
theorem mem_of_sphereProduct_basis {n m : ℕ} {a : CohomologyGroup k X n} {b : CohomologyGroup k X m}
    (hb : Function.Bijective fun c : Fin 4 → k =>
      ∑ j, c j • (![1, DirectSum.of (CohomologyGroup k X) n a,
        DirectSum.of (CohomologyGroup k X) m b,
        DirectSum.of (CohomologyGroup k X) n a * DirectSum.of (CohomologyGroup k X) m b] :
          Fin 4 → CohomologyRing k X) j)
    (Q : ∀ i, Submodule k (CohomologyGroup k X i)) (h1 : one PUnit.{1} X k ∈ Q 0) (ha : a ∈ Q n)
    (hbQ : b ∈ Q m) (hab : ringCup rfl a b ∈ Q (n + m)) {i : ℕ} (v : CohomologyGroup k X i) :
    v ∈ Q i := by
  refine mem_of_homogeneous_basis (d := ![0, n, m, n + m]) hb Q (fun j => ?_) v
  fin_cases j
  · exact ⟨_, h1, rfl⟩
  · exact ⟨_, ha, rfl⟩
  · exact ⟨_, hbQ, rfl⟩
  · exact ⟨_, hab, of_mul_of_eq rfl a b⟩

/-- **Cohomology connected sums `P²(q) # −P²(q)`**: the Čech cohomology ring of `X` with
coefficients in `k` is generated by classes `u`, `v` of degree `q` with `u v = 0` and
`u² = −v² ≠ 0`; that is, `1, u, v, u²` is a basis (Bredon, *Introduction to Compact Transformation
Groups*, Theorem VII.8.1, p. 410). -/
def IsCohomologyProjectiveSum (q : ℕ) : Prop :=
  ∃ u v : CohomologyGroup k X q,
    (Function.Bijective fun c : Fin 4 → k =>
      ∑ j, c j • (![1, DirectSum.of (CohomologyGroup k X) q u,
        DirectSum.of (CohomologyGroup k X) q v,
        DirectSum.of (CohomologyGroup k X) q u * DirectSum.of (CohomologyGroup k X) q u] :
          Fin 4 → CohomologyRing k X) j) ∧
    DirectSum.of (CohomologyGroup k X) q u * DirectSum.of (CohomologyGroup k X) q v = 0 ∧
    DirectSum.of (CohomologyGroup k X) q u * DirectSum.of (CohomologyGroup k X) q u =
      -(DirectSum.of (CohomologyGroup k X) q v * DirectSum.of (CohomologyGroup k X) q v)

end Cech

end TopComb
