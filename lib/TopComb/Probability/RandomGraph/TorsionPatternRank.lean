module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import TauCeti.Algebra.Homology.ModuleCat.Basic

/-! # An integral torsion witness from a mod-two cycle and a projected block

The odd-cycle incidence block has trivial integral kernel. If a chain has
odd coefficients on its five witness columns and an even boundary, taking
half the boundary gives a nonzero order-two class in the cokernel. Indeed, if
the half-boundary were an integral boundary, subtracting twice a preimage
from the chain would be a kernel vector with odd witness coefficients. The
five projected equations forbid this. For a genuine chain complex with
torsion-free term below, the same witness is an actual homology class.

This avoids both a determinant comparison across different fields and an
inference from torsion of a minor alone.
-/

@[expose] public section
noncomputable section

open Matrix Set CategoryTheory HomologicalComplex
universe u

namespace TopComb.RandomGraph

variable {I J : Type*}

/-- An odd-cycle sum system on five integer variables has only the zero solution. -/
theorem pentagon_sum_kernel_zero (x : Fin 5 → ℤ)
    (h : ∀ i : Fin 5, x i + x (i+1) = 0) (i : Fin 5) : x i = 0 := by
  have h0 : x 0 + x 1 = 0 := h 0
  have h1 : x 1 + x 2 = 0 := h 1
  have h2 : x 2 + x 3 = 0 := h 2
  have h3 : x 3 + x 4 = 0 := h 3
  have h4 : x 4 + x 0 = 0 := h 4
  fin_cases i
  · change x 0 = 0; omega
  · change x 1 = 0; omega
  · change x 2 = 0; omega
  · change x 3 = 0; omega
  · change x 4 = 0; omega

/-- A signed pentagonal projection forces all five projected witness
coefficients of any integral kernel vector to vanish. The signs permit
independent orientation choices for both rows and columns. -/
theorem signed_pentagon_projection_kernel_zero
    (D : (J → ℤ) →ₗ[ℤ] (I → ℤ)) (r : Fin 5 → I) (w : Fin 5 → J)
    (rs cs : Fin 5 → ℤ) (hcs : ∀ i, cs i ≠ 0)
    (hblock : ∀ (x : J → ℤ) (i : Fin 5), rs i * D x (r i) =
      cs i * x (w i) + cs (i+1) * x (w (i+1)))
    {x : J → ℤ} (hx : D x = 0) (i : Fin 5) : x (w i) = 0 := by
  let y : Fin 5 → ℤ := fun j => cs j * x (w j)
  have hy (j : Fin 5) : y j + y (j+1) = 0 := by
    have h := hblock x j
    rw [hx] at h
    simpa [y] using h.symm
  exact (mul_eq_zero.1 (pentagon_sum_kernel_zero y hy i)).resolve_left (hcs i)

/-- Half an even boundary with an odd coefficient in a kernel-detected
position is not itself an integral boundary. -/
theorem exists_half_boundary_not_in_range
    (D : (J → ℤ) →ₗ[ℤ] (I → ℤ)) (w : J)
    (hker : ∀ x, D x = 0 → x w = 0)
    (z : J → ℤ) (hodd : Odd (z w)) (heven : ∀ i, Even (D z i)) :
    ∃ y : I → ℤ, D z = (2 : ℤ) • y ∧ y ∉ LinearMap.range D := by
  let y : I → ℤ := fun i => (heven i).choose
  have hy : D z = (2 : ℤ) • y := by
    funext i
    have h := (heven i).choose_spec
    change D z i = 2 * y i
    change D z i = y i + y i at h
    omega
  refine ⟨y,hy,?_⟩
  rintro ⟨x,hx⟩
  have hzero : D (z - (2 : ℤ) • x) = 0 := by
    rw [map_sub,map_smul,hx,hy,sub_self]
  have h := hker _ hzero
  change z w - 2 * x w = 0 at h
  obtain ⟨k,hk⟩ := hodd
  omega

/-- The obstruction is an actual nonzero order-two cokernel element. -/
theorem exists_two_torsion_cokernel_of_projection
    (D : (J → ℤ) →ₗ[ℤ] (I → ℤ)) (w : J)
    (hker : ∀ x, D x = 0 → x w = 0)
    (z : J → ℤ) (hodd : Odd (z w)) (heven : ∀ i, Even (D z i)) :
    ∃ u : (I → ℤ) ⧸ LinearMap.range D, u ≠ 0 ∧ (2 : ℤ) • u = 0 := by
  obtain ⟨y,hy,hn⟩ := exists_half_boundary_not_in_range D w hker z hodd heven
  let q := (LinearMap.range D).mkQ
  refine ⟨q y,?_ ,?_⟩
  · exact fun h => hn ((Submodule.Quotient.mk_eq_zero _).1 h)
  · rw [← map_smul,← hy]
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨z,rfl⟩

variable [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
/-- The mod-two cycle has an integer lift with odd coefficients at every
position where the cycle coefficient is one, and with even integral boundary. -/
theorem lift_modTwo_matrix_cycle (A : Matrix I J ℤ) (z : J → ZMod 2)
    (hz : (A.map (Int.castRingHom (ZMod 2))).mulVec z = 0) :
    ∃ v : J → ℤ, (∀ j, z j = 1 → Odd (v j)) ∧ ∀ i, Even (A.mulVec v i) := by
  let v : J → ℤ := fun j => (z j).val
  refine ⟨v,fun j hj => ?_,fun i => ?_⟩
  · change Odd (Int.ofNat ((z j).val))
    rw [hj]
    change Odd (1 : ℤ)
    decide
  · apply even_iff_two_dvd.2
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1
    have h := congrFun hz i
    change ((A.map (Int.castRingHom (ZMod 2))).mulVec z) i = 0 at h
    have he : ((A.mulVec v i : ℤ) : ZMod 2) =
        ((A.map (Int.castRingHom (ZMod 2))).mulVec z) i := by
      simp [Matrix.mulVec,dotProduct,v,Int.cast_sum,Int.cast_mul]
    exact he.trans h

/-- The actual signed matrix block supplies the projected equations. Exterior
columns are zero on these rows, while each row has its two specified entries. -/
theorem signed_pentagon_matrix_projection (A : Matrix I J ℤ)
    (r : Fin 5 → I) (w : Fin 5 → J) (rs cs : Fin 5 → ℤ)
    (hblock : ∀ i j, rs i * A (r i) j =
      (if j = w i then cs i else 0) + (if j = w (i+1) then cs (i+1) else 0))
    (x : J → ℤ) (i : Fin 5) :
    rs i * A.mulVecLin x (r i) =
      cs i * x (w i) + cs (i+1) * x (w (i+1)) := by
  change rs i * (A.mulVec x) (r i) = _
  rw [Matrix.mulVec,dotProduct,Finset.mul_sum]
  simp_rw [← mul_assoc,hblock,add_mul]
  rw [Finset.sum_add_distrib]
  simp

/-- The signed pentagonal block and an actual mod-two cycle through its
witness columns give genuine two-torsion in the integral matrix cokernel. -/
theorem exists_two_torsion_cokernel_of_pentagon_matrix
    (A : Matrix I J ℤ) (r : Fin 5 → I) (w : Fin 5 → J) (rs cs : Fin 5 → ℤ)
    (hcs : ∀ i, cs i ≠ 0)
    (hblock : ∀ i j, rs i * A (r i) j =
      (if j = w i then cs i else 0) + (if j = w (i+1) then cs (i+1) else 0))
    (z : J → ZMod 2) (hz : (A.map (Int.castRingHom (ZMod 2))).mulVec z = 0)
    (hzw : z (w 0) = 1) :
    ∃ u : (I → ℤ) ⧸ LinearMap.range A.mulVecLin, u ≠ 0 ∧ (2 : ℤ) • u = 0 := by
  obtain ⟨v,hodd,heven⟩ := lift_modTwo_matrix_cycle A z hz
  exact exists_two_torsion_cokernel_of_projection A.mulVecLin (w 0)
    (fun x hx => signed_pentagon_projection_kernel_zero A.mulVecLin r w rs cs hcs
      (signed_pentagon_matrix_projection A r w rs cs hblock) hx 0)
    v (hodd _ hzw) heven


/-- In a chain complex of integer modules, an integral half-boundary which
is not a boundary is an actual order-two homology class, as long as the
term below has no integer torsion. -/
theorem exists_two_torsion_homology_of_half_boundary
    (K : ChainComplex (ModuleCat.{u} ℤ) ℕ) (n : ℕ)
    [Module.IsTorsionFree ℤ (K.X ((ComplexShape.down ℕ).next n))]
    (z : K.X (n+1)) (b : K.X n)
    (hb : K.d (n+1) n z = (2 : ℤ) • b)
    (hn : ∀ x : K.X (n+1), K.d (n+1) n x ≠ b) :
    ∃ u : K.homology n, u ≠ 0 ∧ (2 : ℤ) • u = 0 := by
  have hcycle : K.d n ((ComplexShape.down ℕ).next n) b = 0 := by
    have hz := congrArg (K.d n ((ComplexShape.down ℕ).next n)) hb
    rw [d_comp_d_apply,map_zsmul] at hz
    have := HasUniqueDiv.of_isTorsionFree ℤ (K.X ((ComplexShape.down ℕ).next n))
    exact (IsAddTorsionFree.zsmul_eq_zero_iff_right (show (2 : ℤ) ≠ 0 by decide)).1 hz.symm
  let c := K.moduleCatCyclesMk b ((ComplexShape.down ℕ).next n) rfl hcycle
  have hc : K.iCycles n c = b := K.iCycles_moduleCatCyclesMk n b _ rfl hcycle
  refine ⟨K.homologyπ n c,?_,?_⟩
  · intro h
    obtain ⟨x,hx⟩ := (K.moduleCat_homologyπ_eq_zero_iff (ChainComplex.prev ℕ n) c).1 h
    apply hn x
    rw [← K.moduleCat_iCycles_toCycles_apply,hx,hc]
  · have he : K.toCycles (n+1) n z = (2 : ℤ) • c := by
      apply K.moduleCat_iCycles_injective n
      rw [K.moduleCat_iCycles_toCycles_apply,map_zsmul,hc]
      exact hb
    rw [← map_zsmul,← he]
    exact (K.moduleCat_homologyπ_eq_zero_iff (ChainComplex.prev ℕ n) _).2 ⟨z,rfl⟩

/-- The signed pentagonal block of the actual integer boundary matrix of a
chain complex and a mod-two cycle through a witness column force nonzero
two-torsion in the actual homology object. The two linear equivalences are
the row and column coordinates for this boundary matrix. -/
theorem exists_two_torsion_homology_of_pentagon_matrix
    (K : ChainComplex (ModuleCat.{u} ℤ) ℕ) (n : ℕ)
    [Module.IsTorsionFree ℤ (K.X ((ComplexShape.down ℕ).next n))]
    (ei : K.X n ≃ₗ[ℤ] (I → ℤ))
    (ej : K.X (n+1) ≃ₗ[ℤ] (J → ℤ))
    (A : Matrix I J ℤ)
    (hA : ∀ x : J → ℤ, ei (K.d (n+1) n (ej.symm x)) = A.mulVec x)
    (r : Fin 5 → I) (w : Fin 5 → J) (rs cs : Fin 5 → ℤ)
    (hcs : ∀ i, cs i ≠ 0)
    (hblock : ∀ i j, rs i * A (r i) j =
      (if j = w i then cs i else 0) + (if j = w (i+1) then cs (i+1) else 0))
    (z : J → ZMod 2) (hz : (A.map (Int.castRingHom (ZMod 2))).mulVec z = 0)
    (hzw : z (w 0) = 1) :
    ∃ u : K.homology n, u ≠ 0 ∧ (2 : ℤ) • u = 0 := by
  obtain ⟨v,hodd,heven⟩ := lift_modTwo_matrix_cycle A z hz
  obtain ⟨y,hy,hn⟩ := exists_half_boundary_not_in_range A.mulVecLin (w 0)
    (fun x hx => signed_pentagon_projection_kernel_zero A.mulVecLin r w rs cs hcs
      (signed_pentagon_matrix_projection A r w rs cs hblock) hx 0)
    v (hodd _ hzw) heven
  have hb : K.d (n+1) n (ej.symm v) = (2 : ℤ) • ei.symm y := by
    apply ei.injective
    rw [hA,map_zsmul,ei.apply_symm_apply]
    exact hy
  refine exists_two_torsion_homology_of_half_boundary K n (ej.symm v) (ei.symm y) hb ?_
  intro x hx
  apply hn
  refine ⟨ej x,?_⟩
  have h := hA (ej x)
  rw [ej.symm_apply_apply,hx,ei.apply_symm_apply] at h
  exact h.symm


omit [DecidableEq J] in
/-- A rational filling of an integral vector gives a positive integer multiple
which admits an integral filling, by taking a common denominator. -/
theorem clear_matrix_denominators (A : Matrix I J ℤ) (a : I → ℤ) (x : J → ℚ)
    (hx : (A.map (Int.castRingHom ℚ)).mulVec x = fun i => (a i : ℚ)) :
    ∃ (m : ℕ) (z : J → ℤ), 0 < m ∧ A.mulVec z = (m : ℤ) • a := by
  classical
  let m : ℕ := ∏ j : J, (x j).den
  have hm : 0 < m := Finset.prod_pos fun j _ => Rat.den_pos _
  have hdvd (j : J) : (x j).den ∣ m :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  choose k hk using hdvd
  let z : J → ℤ := fun j => (k j : ℤ) * (x j).num
  have hz (j : J) : (z j : ℚ) = (m : ℚ) * x j := by
    change (((k j : ℤ) * (x j).num : ℤ) : ℚ) = _
    push_cast
    have hden : ((x j).den : ℚ) ≠ 0 := by exact_mod_cast Rat.den_nz (x j)
    calc
      (k j : ℚ) * (x j).num = ((x j).den * (k j : ℚ)) * ((x j).num / ((x j).den : ℚ)) := by
        field_simp
      _ = (m : ℚ) * x j := by rw [Rat.num_div_den, ← Nat.cast_mul, ← hk]
  refine ⟨m,z,hm,?_⟩
  funext i
  have h := congrFun hx i
  have hcast : ((A.mulVec z i : ℤ) : ℚ) = (m : ℚ) *
      ((A.map (Int.castRingHom ℚ)).mulVec x) i := by
    simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,
      Int.cast_sum,Int.cast_mul,hz,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change (A i j : ℚ) * ((m : ℚ) * x j) = (m : ℚ) * ((A i j : ℚ) * x j)
    ring
  have h' : ((A.mulVec z i : ℤ) : ℚ) = (m : ℚ) * (a i : ℚ) := hcast.trans (congrArg (_ * ·) h)
  change A.mulVec z i = (m : ℤ) * a i
  exact_mod_cast h'

/-- A finite-order element all of whose positive annihilators are even yields
a nonzero element of order two. -/
theorem exists_order_two_of_even_annihilators {H : Type*} [AddCommGroup H] (u : H)
    (hfin : ∃ k : ℕ, 0<k ∧ k • u = 0)
    (heven : ∀ k : ℕ, k • u = 0 → 2 ∣ k) :
    ∃ v : H, v ≠ 0 ∧ (2 : ℤ) • v = 0 := by
  classical
  let m := Nat.find hfin
  have hm : 0 < m ∧ m • u = 0 := Nat.find_spec hfin
  obtain ⟨k,hk⟩ := heven m hm.2
  have hkpos : 0 < k := by omega
  have hlt : k < m := by omega
  let v := k • u
  refine ⟨v,?_ ,?_⟩
  · intro hv
    exact (not_le_of_gt hlt) (Nat.find_min' hfin ⟨hkpos,hv⟩)
  · have htwo : (2:ℕ) • v = 0 := by
      change 2 • (k • u) = 0
      rw [← mul_nsmul,mul_comm k 2,← hk]
      exact hm.2
    simpa only [two_nsmul,two_zsmul] using htwo

/-- Reduction modulo two followed by summation over the specified rows. -/
def modTwoRowEval (r : Fin 5 → I) : (I → ℤ) →+ ZMod 2 where
  toFun x := ∑ i, (x (r i) : ZMod 2)
  map_zero' := by simp
  map_add' x y := by simp [Int.cast_add,Finset.sum_add_distrib]

omit [DecidableEq J] in
/-- If every column has even sum on the selected rows, the row functional
vanishes on all integral matrix boundaries. -/
theorem modTwoRowEval_mulVec_eq_zero (A : Matrix I J ℤ) (r : Fin 5 → I)
    (hcol : ∀ j, ∑ i : Fin 5, (A (r i) j : ZMod 2) = 0) (v : J → ℤ) :
    modTwoRowEval r (A.mulVec v) = 0 := by
  change (∑ i : Fin 5, ((A.mulVec v (r i) : ℤ) : ZMod 2)) = 0
  simp only [Matrix.mulVec,dotProduct,Int.cast_sum,Int.cast_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  rw [← Finset.sum_mul,hcol,zero_mul]

omit [DecidableEq J] in
/-- An integral cycle that is filled rationally and detected modulo two by a
functional killing every integral boundary represents nonzero torsion of
even order. Consequently the actual integral homology has two-torsion. -/
theorem exists_two_torsion_homology_of_rational_fill_detected
    (K : ChainComplex (ModuleCat.{u} ℤ) ℕ) (n : ℕ)
    (ei : K.X n ≃ₗ[ℤ] (I → ℤ))
    (ej : K.X (n+1) ≃ₗ[ℤ] (J → ℤ))
    (A : Matrix I J ℤ)
    (hA : ∀ x : J → ℤ, ei (K.d (n+1) n (ej.symm x)) = A.mulVec x)
    (a : I → ℤ)
    (hcycle : K.d n ((ComplexShape.down ℕ).next n) (ei.symm a) = 0)
    (x : J → ℚ)
    (hfill : (A.map (Int.castRingHom ℚ)).mulVec x = fun i => (a i : ℚ))
    (φ : (I → ℤ) →+ ZMod 2) (hφ : ∀ z, φ (A.mulVec z) = 0)
    (hdet : φ a = 1) :
    ∃ u : K.homology n, u ≠ 0 ∧ (2 : ℤ) • u = 0 := by
  obtain ⟨m,z,hm,hz⟩ := clear_matrix_denominators A a x hfill
  let c := K.moduleCatCyclesMk (ei.symm a) _ rfl hcycle
  let u := K.homologyπ n c
  have hc : K.iCycles n c = ei.symm a :=
    K.iCycles_moduleCatCyclesMk n _ _ rfl hcycle
  have hzm : K.toCycles (n+1) n (ej.symm z) = m • c := by
    apply K.moduleCat_iCycles_injective n
    rw [K.moduleCat_iCycles_toCycles_apply,map_nsmul,hc]
    apply ei.injective
    rw [hA,map_nsmul,ei.apply_symm_apply]
    simpa only [natCast_zsmul] using hz
  have hmu : m • u = 0 := by
    change m • K.homologyπ n c = 0
    rw [← map_nsmul,← hzm]
    exact (K.moduleCat_homologyπ_eq_zero_iff (ChainComplex.prev ℕ n) _).2
      ⟨ej.symm z,rfl⟩
  refine exists_order_two_of_even_annihilators u ⟨m,hm,hmu⟩ ?_
  intro k hk
  change k • K.homologyπ n c = 0 at hk
  rw [← map_nsmul] at hk
  obtain ⟨w,hw⟩ := (K.moduleCat_homologyπ_eq_zero_iff (ChainComplex.prev ℕ n) _).1 hk
  have hw' := congrArg (K.iCycles n) hw
  rw [K.moduleCat_iCycles_toCycles_apply,map_nsmul,hc] at hw'
  have hw'' := hA (ej w)
  rw [ej.symm_apply_apply,hw',map_nsmul,ei.apply_symm_apply] at hw''
  have hmod : (k : ZMod 2) = 0 := by
    have h := hφ (ej w)
    rw [← hw'',map_nsmul,hdet,nsmul_one] at h
    exact h
  exact (ZMod.natCast_eq_zero_iff k 2).1 hmod

omit [DecidableEq J] in
/-- The rational filling and selected-row parity test specialized to the signed
pentagon's five designated rows. -/
theorem exists_two_torsion_homology_of_rational_fill_row_parity
    (K : ChainComplex (ModuleCat.{u} ℤ) ℕ) (n : ℕ)
    (ei : K.X n ≃ₗ[ℤ] (I → ℤ))
    (ej : K.X (n+1) ≃ₗ[ℤ] (J → ℤ))
    (A : Matrix I J ℤ)
    (hA : ∀ x : J → ℤ, ei (K.d (n+1) n (ej.symm x)) = A.mulVec x)
    (a : I → ℤ)
    (hcycle : K.d n ((ComplexShape.down ℕ).next n) (ei.symm a) = 0)
    (x : J → ℚ)
    (hfill : (A.map (Int.castRingHom ℚ)).mulVec x = fun i => (a i : ℚ))
    (r : Fin 5 → I) (hcol : ∀ j, ∑ i : Fin 5, (A (r i) j : ZMod 2) = 0)
    (hdet : ∑ i : Fin 5, (a (r i) : ZMod 2) = 1) :
    ∃ u : K.homology n, u ≠ 0 ∧ (2 : ℤ) • u = 0 :=
  exists_two_torsion_homology_of_rational_fill_detected K n ei ej A hA a hcycle x hfill
    (modTwoRowEval r) (modTwoRowEval_mulVec_eq_zero A r hcol) hdet

end TopComb.RandomGraph
