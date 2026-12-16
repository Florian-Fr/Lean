module

public import TopComb.TopObstruction.Homogeneous
public import TopComb.AKS.Extension
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# Generic equivariant vertex values

Step 4 of the proof of Özaydin's theorem in arXiv:1605.05141, §3.2. Let a finite group `G` act on
the vertex set `U` of a free complex `K` in which no face contains two vertices of one orbit, and
linearly on `V` through `ρ`. Then there are vertex values `y : U → V` with `y (g • u) = ρ g (y u)`
that are generic (`exists_generic`):

* the values on a face with at most `dim V` vertices are linearly independent;
* the values on a face with `dim V + 1` vertices are affinely independent;
* for each of finitely many nonzero directions `w`, the values on a face with `dim V - 1`
  vertices together with `w` are linearly independent.

The values are averages `y u = ∑_g ρ g (z (g⁻¹ • u))` of arbitrary values `z`; each condition is
the nonvanishing of a determinant, a polynomial in the coordinates of `z`
(`IsPolyFn`), which is not identically zero because the vertices of a face lie in distinct
orbits (`avgLin_witness`). A finite family of nonzero polynomials over `ℝ` has a common
non-root (`exists_forall_ne_zero`).
-/

noncomputable section

open Finset

namespace TopComb.TopObstruction

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ}
  (b : Module.Basis (Fin (m + 1)) ℝ V) {U : Type*}

/-- The coordinates of a family of vectors indexed by `U`. -/
def zcoord (z : U → V) : U × Fin (m + 1) → ℝ := fun uk => b.repr (z uk.1) uk.2

/-- A polynomial function of the coordinates of `z : U → V`. -/
def IsPolyFn (f : (U → V) → ℝ) : Prop :=
  ∃ P : MvPolynomial (U × Fin (m + 1)) ℝ, ∀ z, f z = MvPolynomial.eval (zcoord b z) P

namespace IsPolyFn

variable {b}

theorem congr {f g : (U → V) → ℝ} (hf : IsPolyFn b f) (h : ∀ z, g z = f z) : IsPolyFn b g := by
  obtain ⟨P, hP⟩ := hf
  exact ⟨P, fun z => by rw [h, hP]⟩

theorem const (c : ℝ) : IsPolyFn b (U := U) fun _ => c :=
  ⟨MvPolynomial.C c, fun z => by simp⟩

theorem add {f g : (U → V) → ℝ} (hf : IsPolyFn b f) (hg : IsPolyFn b g) :
    IsPolyFn b fun z => f z + g z := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P + Q, fun z => by simp [hP, hQ]⟩

theorem mul {f g : (U → V) → ℝ} (hf : IsPolyFn b f) (hg : IsPolyFn b g) :
    IsPolyFn b fun z => f z * g z := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P * Q, fun z => by simp [hP, hQ]⟩

theorem sum {ι : Type*} (s : Finset ι) {f : ι → (U → V) → ℝ} (hf : ∀ i ∈ s, IsPolyFn b (f i)) :
    IsPolyFn b fun z => ∑ i ∈ s, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (const 0).congr fun z => by simp
  | insert i s hi ih =>
    refine ((hf i (mem_insert_self _ _)).add (ih fun j hj => hf j (mem_insert_of_mem hj))).congr
      fun z => ?_
    rw [Finset.sum_insert hi]

theorem prod {ι : Type*} (s : Finset ι) {f : ι → (U → V) → ℝ} (hf : ∀ i ∈ s, IsPolyFn b (f i)) :
    IsPolyFn b fun z => ∏ i ∈ s, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (const 1).congr fun z => by simp
  | insert i s hi ih =>
    refine ((hf i (mem_insert_self _ _)).mul (ih fun j hj => hf j (mem_insert_of_mem hj))).congr
      fun z => ?_
    rw [Finset.prod_insert hi]

theorem coord (u : U) (k : Fin (m + 1)) : IsPolyFn b fun z => b.repr (z u) k :=
  ⟨MvPolynomial.X (u, k), fun z => by simp [zcoord]⟩

/-- The coordinates of a linear function of `z` are polynomial. -/
theorem repr_linear [Fintype U] [DecidableEq U] (L : (U → V) →ₗ[ℝ] V) (k : Fin (m + 1)) :
    IsPolyFn b fun z => b.repr (L z) k := by
  have h2 : ∀ (z : U → V) (u : U),
      L (Pi.single u (z u)) = ∑ j, b.repr (z u) j • L (Pi.single u (b j)) := by
    intro z u
    calc L (Pi.single u (z u)) = (L ∘ₗ LinearMap.single ℝ (fun _ : U => V) u) (z u) := rfl
      _ = (L ∘ₗ LinearMap.single ℝ (fun _ : U => V) u) (∑ j, b.repr (z u) j • b j) := by
          rw [b.sum_repr]
      _ = ∑ j, b.repr (z u) j • L (Pi.single u (b j)) := by
          simp only [map_sum, map_smul]
          rfl
  have h : ∀ z : U → V, b.repr (L z) k =
      ∑ u, ∑ j, b.repr (z u) j * b.repr (L (Pi.single u (b j))) k := by
    intro z
    have h1 : L z = ∑ u, L (Pi.single u (z u)) := by
      conv_lhs => rw [← Finset.univ_sum_single z]
      rw [map_sum]
    rw [h1]
    simp [h2]
  exact (sum univ fun u _ => sum univ fun j _ => (coord u j).mul (const _)).congr h

/-- The determinant of polynomial vectors is polynomial. -/
theorem det (v : Fin (m + 1) → (U → V) → V) (hv : ∀ i k, IsPolyFn b fun z => b.repr (v i z) k) :
    IsPolyFn b fun z => b.det fun i => v i z := by
  refine (sum univ fun σ _ => (const ((Equiv.Perm.sign σ : ℤ) : ℝ)).mul
    (prod univ fun i _ => hv i (σ i))).congr fun z => ?_
  rw [Module.Basis.det_apply, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  simp [Module.Basis.toMatrix_apply]

end IsPolyFn

/-- A finite family of polynomial functions, none identically zero, has a common non-root. -/
theorem exists_forall_ne_zero {ι : Type*} (s : Finset ι) (f : ι → (U → V) → ℝ)
    (hf : ∀ i ∈ s, IsPolyFn b (f i)) (hne : ∀ i ∈ s, ∃ z, f i z ≠ 0) :
    ∃ z, ∀ i ∈ s, f i z ≠ 0 := by
  classical
  choose! P hP using hf
  have hP0 : ∀ i ∈ s, P i ≠ 0 := by
    intro i hi h0
    obtain ⟨z, hz⟩ := hne i hi
    apply hz
    rw [hP i hi z, h0, map_zero]
  have hprod : ∏ i ∈ s, P i ≠ 0 := Finset.prod_ne_zero_iff.2 hP0
  obtain ⟨a, ha⟩ : ∃ a, MvPolynomial.eval a (∏ i ∈ s, P i) ≠ 0 := by
    by_contra h
    push Not at h
    exact hprod (MvPolynomial.funext fun a => by rw [h a, map_zero])
  let z : U → V := fun u => ∑ k, a (u, k) • b k
  have hz : zcoord b z = a := by
    funext ⟨u, k⟩
    simp [zcoord, z, Finsupp.single_apply]
  refine ⟨z, fun i hi h0 => ha ?_⟩
  rw [map_prod]
  exact Finset.prod_eq_zero hi (by rw [← hz, ← hP i hi z, h0])

/-! ## Averaged vertex values -/

variable {G : Type*} [Group G] [Fintype G] [MulAction G U]

/-- The averaged value at `u`: `z ↦ ∑_g ρ g (z (g⁻¹ • u))`. -/
def avgLin (ρ : G →* (V ≃L[ℝ] V)) (u : U) : (U → V) →ₗ[ℝ] V :=
  ∑ g : G, (ρ g : V →L[ℝ] V).toLinearMap ∘ₗ LinearMap.proj (g⁻¹ • u)

theorem avgLin_apply (ρ : G →* (V ≃L[ℝ] V)) (u : U) (z : U → V) :
    avgLin ρ u z = ∑ g, ρ g (z (g⁻¹ • u)) := by
  simp [avgLin, LinearMap.sum_apply]

theorem avgLin_smul (ρ : G →* (V ≃L[ℝ] V)) (g : G) (u : U) (z : U → V) :
    avgLin ρ (g • u) z = ρ g (avgLin ρ u z) := by
  rw [avgLin_apply, avgLin_apply, map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun h => ?_
  have hmul : ∀ (a c : G) (v : V), ρ a (ρ c v) = ρ (a * c) v := fun a c v => by
    rw [map_mul]
    rfl
  simp only [Equiv.coe_mulLeft, hmul, mul_inv_cancel_left, mul_inv_rev, inv_inv, mul_smul]

/-- Prescribed averaged values on a face whose vertices lie in distinct orbits. -/
theorem avgLin_witness (ρ : G →* (V ≃L[ℝ] V)) {K : Set (Finset U)} (hK : AKS.FreeCx G K)
    (htr : ∀ c ∈ K, ∀ u ∈ c, ∀ g : G, g • u ∈ c → g • u = u) {c : Finset U} (hc : c ∈ K)
    {k : ℕ} {x : Fin k → U} (hx : Function.Injective x) (hxc : ∀ i, x i ∈ c) (t : Fin k → V) :
    ∃ z : U → V, ∀ i, avgLin ρ (x i) z = t i := by
  classical
  refine ⟨fun u => ∑ l, if x l = u then t l else 0, fun i => ?_⟩
  rw [avgLin_apply, Finset.sum_eq_single (1 : G)]
  · simp only [inv_one, one_smul, map_one]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]
      rfl
    · intro l _ hl
      exact ite_eq_right fun h => hl (hx h)
    · simp
  · intro g _ hg
    rw [Finset.sum_eq_zero, map_zero]
    intro l _
    refine ite_eq_right fun h => hg ?_
    have hmem : g⁻¹ • x i ∈ c := h ▸ hxc l
    have hfix : g⁻¹ • x i = x i := htr c hc (x i) (hxc i) g⁻¹ hmem
    have hsing : ({x i} : Finset U) ∈ K :=
      hK.down c hc _ (Finset.singleton_subset_iff.2 (hxc i)) (Finset.singleton_nonempty _)
    have h1 : AKS.fAct g⁻¹ ({x i} : Finset U) = {x i} := by
      simp [AKS.fAct, hfix]
    exact inv_eq_one.1 (hK.free _ _ hsing h1)
  · simp

/-- A nonzero vector together with all basis vectors but one is linearly independent. -/
theorem linearIndependent_snoc_basis {w : V} {j : Fin (m + 1)} (hw : b.repr w j ≠ 0) :
    LinearIndependent ℝ (Fin.snoc (fun i => b (j.succAbove i)) w : Fin (m + 1) → V) := by
  refine (b.linearIndependent.comp _ (Fin.succAbove_right_injective)).finSnoc fun hspan => hw ?_
  have hle : Submodule.span ℝ (Set.range fun i => b (j.succAbove i)) ≤
      LinearMap.ker (b.coord j) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    simp
  exact hle hspan

theorem det_ne_zero_of_linearIndependent [FiniteDimensional ℝ V] {v : Fin (m + 1) → V}
    (hv : LinearIndependent ℝ v) : b.det v ≠ 0 := by
  have hspan := hv.span_eq_top_of_card_eq_finrank'
    (by rw [Fintype.card_fin, Module.finrank_eq_card_basis b, Fintype.card_fin])
  exact ((Module.Basis.is_basis_iff_det b).1 ⟨hv, hspan⟩).ne_zero

/-- **Generic equivariant vertex values.** -/
theorem exists_generic [Fintype U] [DecidableEq U] [FiniteDimensional ℝ V]
    (ρ : G →* (V ≃L[ℝ] V)) {K : Set (Finset U)}
    (hK : AKS.FreeCx G K) (htr : ∀ c ∈ K, ∀ u ∈ c, ∀ g : G, g • u ∈ c → g • u = u)
    (W : Finset V) (hW : ∀ w ∈ W, w ≠ 0) :
    ∃ y : U → V, (∀ (g : G) u, y (g • u) = ρ g (y u)) ∧
      (∀ c ∈ K, ∀ (k : ℕ) (x : Fin k → U), k ≤ m + 1 → Function.Injective x →
        (∀ i, x i ∈ c) → LinearIndependent ℝ fun i => y (x i)) ∧
      (∀ c ∈ K, ∀ x : Fin (m + 2) → U, Function.Injective x → (∀ i, x i ∈ c) →
        hdet b (fun i => y (x i)) ≠ 0) ∧
      (∀ w ∈ W, ∀ c ∈ K, ∀ x : Fin m → U, Function.Injective x → (∀ i, x i ∈ c) →
        LinearIndependent ℝ (Fin.snoc (fun i => y (x i)) w : Fin (m + 1) → V)) := by
  classical
  let ι := (Σ k : Fin (m + 2), (Fin k → U)) ⊕ (Fin (m + 2) → U) ⊕ (W × (Fin m → U))
  let good : ι → Prop := fun i => match i with
    | .inl ⟨_, x⟩ => Function.Injective x ∧ ∃ c ∈ K, ∀ l, x l ∈ c
    | .inr (.inl x) => Function.Injective x ∧ ∃ c ∈ K, ∀ l, x l ∈ c
    | .inr (.inr (_, x)) => Function.Injective x ∧ ∃ c ∈ K, ∀ l, x l ∈ c
  let pad : (k : Fin (m + 2)) → (Fin k → U) → (U → V) → Fin (m + 1) → V :=
    fun k x z i => if h : (i : ℕ) < k then avgLin ρ (x ⟨i, h⟩) z else b i
  let f : ι → (U → V) → ℝ := fun i => match i with
    | .inl ⟨k, x⟩ => fun z => b.det (pad k x z)
    | .inr (.inl x) => fun z => b.det fun i => avgLin ρ (x i.succ) z - avgLin ρ (x 0) z
    | .inr (.inr (w, x)) => fun z => b.det (Fin.snoc (fun i => avgLin ρ (x i) z) w.1)
  obtain ⟨z, hz⟩ := exists_forall_ne_zero b (univ.filter good) f (by
    intro i _
    rcases i with ⟨k, x⟩ | x | ⟨w, x⟩
    · refine IsPolyFn.det _ fun i l => ?_
      by_cases h : (i : ℕ) < k
      · exact (IsPolyFn.repr_linear (avgLin ρ (x ⟨i, h⟩)) l).congr fun z => by simp [h]
      · exact (IsPolyFn.const (b.repr (b i) l)).congr fun z => by simp [h]
    · exact IsPolyFn.det _ fun i l =>
        (IsPolyFn.repr_linear (avgLin ρ (x i.succ) - avgLin ρ (x 0)) l).congr fun z => by simp
    · refine IsPolyFn.det _ fun i l => ?_
      cases i using Fin.lastCases with
      | last => exact (IsPolyFn.const (b.repr w.1 l)).congr fun z => by simp
      | cast i =>
        exact (IsPolyFn.repr_linear (avgLin ρ (x i)) l).congr fun z => by simp) (by
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    rcases i with ⟨k, x⟩ | x | ⟨w, x⟩
    · obtain ⟨hx, c, hc, hxc⟩ := hi
      obtain ⟨z, hz⟩ := avgLin_witness ρ hK htr hc hx hxc fun l => b ⟨l, by omega⟩
      refine ⟨z, ?_⟩
      have : pad k x z = b := by
        funext i
        by_cases h : (i : ℕ) < k
        · simp [pad, h, hz]
        · simp [pad, h]
      simp only [f, this, Module.Basis.det_self]
      exact one_ne_zero
    · obtain ⟨hx, c, hc, hxc⟩ := hi
      obtain ⟨z, hz⟩ := avgLin_witness ρ hK htr hc hx hxc
        (Fin.cons 0 fun l => b l : Fin (m + 2) → V)
      refine ⟨z, ?_⟩
      simp only [f, hz, Fin.cons_succ, Fin.cons_zero, sub_zero, Module.Basis.det_self]
      exact one_ne_zero
    · obtain ⟨hx, c, hc, hxc⟩ := hi
      have hw0 := hW w.1 w.2
      obtain ⟨j, hj⟩ : ∃ j, b.repr w.1 j ≠ 0 := by
        by_contra h
        push Not at h
        exact hw0 (b.ext_elem fun j => by simp [h j])
      obtain ⟨z, hz⟩ := avgLin_witness ρ hK htr hc hx hxc fun l => b (j.succAbove l)
      refine ⟨z, ?_⟩
      simp only [f, hz]
      exact det_ne_zero_of_linearIndependent b (linearIndependent_snoc_basis b hj))
  refine ⟨fun u => avgLin ρ u z, fun g u => avgLin_smul ρ g u z, ?_, ?_, ?_⟩
  · intro c hc k x hk hx hxc
    have h := hz (.inl ⟨⟨k, by omega⟩, x⟩) (Finset.mem_filter.2 ⟨mem_univ _, hx, c, hc, hxc⟩)
    have hli : LinearIndependent ℝ (pad ⟨k, by omega⟩ x z) :=
      ((Module.Basis.is_basis_iff_det b).2 (isUnit_iff_ne_zero.2 h)).1
    have hcomp := hli.comp (fun l : Fin k => (⟨l, by omega⟩ : Fin (m + 1)))
      (fun a a' h => by simpa [Fin.ext_iff] using h)
    convert hcomp using 1
    funext l
    simp [pad, l.2]
  · intro c hc x hx hxc
    have h := hz (.inr (.inl x)) (Finset.mem_filter.2 ⟨mem_univ _, hx, c, hc, hxc⟩)
    rw [hdet_eq_det]
    exact h
  · intro w hw c hc x hx hxc
    have h := hz (.inr (.inr (⟨w, hw⟩, x))) (Finset.mem_filter.2 ⟨mem_univ _, hx, c, hc, hxc⟩)
    exact ((Module.Basis.is_basis_iff_det b).2 (isUnit_iff_ne_zero.2 h)).1

end TopComb.TopObstruction
