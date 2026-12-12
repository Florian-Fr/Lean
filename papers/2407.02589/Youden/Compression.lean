module

public import Youden.Defs
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.MeasurableSpace
public import TauCeti.Topology.Algebra.UnitaryGroup
public import TauCeti.MeasureTheory.MeasurableSpace.Selection
public import Mathlib.Data.Fin.Embedding

@[expose] public section

/-!
# Measurable orthogonal compression of a row family

An orthonormal basis of the row span supplies one rotation with the desired
coordinate support. Measurable selection of minimizers on the orthogonal
group then supplies a Borel choice, including on matrices of deficient rank.
-/

noncomputable section

namespace Youden

open MeasureTheory Set Module Submodule
open scoped InnerProductSpace

private abbrev O (n : ℕ) := Matrix.orthogonalGroup (Fin n) ℝ

private abbrev act {n : ℕ} (g : O n) (x : Pt n) : Pt n := Matrix.UnitaryGroup.toLinearIsometryEquiv g x

/-- A rotation puts every row into the prescribed p-coordinate block. -/
private theorem exists_compression {n p : ℕ} (e : Fin p ↪ Fin n) (x : Fin p → Pt n) :
    ∃ g : O n, ∀ i j, j ∉ range e → act g (x i) j=0 := by
  let S := span ℝ (range x)
  have dim : finrank ℝ S ≤ p := by simpa [S, Set.finrank] using (finrank_range_le_card (R:=ℝ) x)
  let f := (Fin.castLEEmb dim).trans e
  let embed := LinearIsometry.piLpExtendByZero 2 ℝ ℝ f
  let L : S →ₗᵢ[ℝ] Pt n := embed.comp (stdOrthonormalBasis ℝ S).repr.toLinearIsometry
  let Q := L.extend.toLinearIsometryEquiv rfl
  obtain ⟨g,hg⟩ := Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective Q
  refine ⟨g,fun i j hj => ?_⟩
  have xi : x i ∈ S := subset_span (mem_range_self i)
  have eq : act g (x i) = L ⟨x i,xi⟩ := by
    change Matrix.UnitaryGroup.toLinearIsometryEquiv g (x i) = _
    rw [hg]
    exact L.extend_apply ⟨x i,xi⟩
  rw [eq]
  apply LinearIsometry.piLpExtendByZero_apply_eq_zero
  rintro ⟨a,rfl⟩
  exact hj ⟨Fin.castLEEmb dim a,rfl⟩

private def outsideEnergy {n p : ℕ} (e : Fin p ↪ Fin n) (x : Fin p → Pt n) (g : O n) : ℝ := by
  classical
  exact ∑ i, ∑ j : {j : Fin n // j ∉ range e}, (act g (x i) j.val)^2

private theorem continuous_outsideEnergy {n p : ℕ} (e : Fin p ↪ Fin n) :
    Continuous (Function.uncurry (outsideEnergy e)) := by
  classical
  change Continuous (fun z : (Fin p → Pt n) × O n => ∑ i, ∑ j : {j : Fin n // j ∉ range e}, (act z.2 (z.1 i) j.val)^2)
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  apply Continuous.pow
  have mat : Continuous (fun z : (Fin p → Pt n) × O n =>
      ((Matrix.UnitaryGroup.toLinearIsometryEquiv z.2).toContinuousLinearEquiv : Pt n →L[ℝ] Pt n)) :=
    (Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv (ι:=Fin n) (𝕜:=ℝ)).comp continuous_snd
  have row : Continuous (fun z : (Fin p → Pt n) × O n => z.1 i) :=
    (continuous_apply i).comp continuous_fst
  exact (EuclideanSpace.proj (𝕜:=ℝ) j.val).continuous.comp (mat.clm_apply row)

private theorem outsideEnergy_nonneg {n p : ℕ} (e : Fin p ↪ Fin n) (x : Fin p → Pt n) (g : O n) :
    0 ≤ outsideEnergy e x g := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem outsideEnergy_zero_iff {n p : ℕ} (e : Fin p ↪ Fin n) (x : Fin p → Pt n) (g : O n) :
    outsideEnergy e x g=0 ↔ ∀ i j, j ∉ range e → act g (x i) j=0 := by
  classical
  constructor
  · intro hz i j hj
    let k : {j : Fin n // j ∉ range e} := ⟨j,hj⟩
    have le : (act g (x i) k.val)^2 ≤ outsideEnergy e x g :=
      (Finset.single_le_sum (f:=fun t : {j : Fin n // j ∉ range e} => (act g (x i) t.val)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f:=fun a : Fin p => ∑ t : {j : Fin n // j ∉ range e}, (act g (x a) t.val)^2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    exact sq_eq_zero_iff.mp (le_antisymm (le.trans hz.le) (sq_nonneg _))
  · intro h
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    rw [h i j.val j.2, zero_pow (by decide : 2 ≠ 0)]

/-- A measurable orthogonal change of coordinates puts all p rows into any
fixed block of p coordinates. No full-rank assumption is required. -/
theorem exists_measurable_compression {n p : ℕ} (e : Fin p ↪ Fin n) :
    ∃ T : (Fin p → Pt n) → Matrix.orthogonalGroup (Fin n) ℝ, Measurable T ∧
      ∀ x i j, j ∉ range e → Matrix.UnitaryGroup.toLinearIsometryEquiv (T x) (x i) j=0 := by
  have : PolishSpace (Matrix (Fin n) (Fin n) ℝ) := inferInstanceAs (PolishSpace (Fin n → Fin n → ℝ))
  have : PolishSpace (O n) := (TauCeti.Matrix.isCompact_unitaryGroup (n:=Fin n) (𝕜:=ℝ)).isClosed.polishSpace
  have feasible (x : Fin p → Pt n) : ∃ g : O n, outsideEnergy e x g=0 := by
    obtain ⟨g,hg⟩ := exists_compression e x
    exact ⟨g,(outsideEnergy_zero_iff e x g).mpr hg⟩
  obtain ⟨T,hT,minimal⟩ := (continuous_outsideEnergy e).exists_measurable_isMinOn (fun x => by
    obtain ⟨g,hg⟩ := feasible x
    exact ⟨g,isMinOn_univ_iff.mpr fun q => hg.le.trans (outsideEnergy_nonneg e x q)⟩)
  refine ⟨T,hT,fun x => (outsideEnergy_zero_iff e x (T x)).mp ?_⟩
  obtain ⟨g,hg⟩ := feasible x
  exact le_antisymm (((isMinOn_univ_iff.mp (minimal x)) g).trans hg.le) (outsideEnergy_nonneg e x _)

/-- Any two independent row families can first be compressed to complementary
coordinate blocks. This is a pointwise orthogonality statement and the two
compressions are separately measurable. -/
theorem exists_measurable_compressions (p q : ℕ) :
    ∃ (L : (Fin p → Pt (p+q)) → Matrix.orthogonalGroup (Fin (p+q)) ℝ)
      (R : (Fin q → Pt (p+q)) → Matrix.orthogonalGroup (Fin (p+q)) ℝ),
      Measurable L ∧ Measurable R ∧ ∀ x y i j,
        inner ℝ (Matrix.UnitaryGroup.toLinearIsometryEquiv (L x) (x i))
          (Matrix.UnitaryGroup.toLinearIsometryEquiv (R y) (y j)) = 0 := by
  obtain ⟨L,mL,hL⟩ := exists_measurable_compression (Fin.castAddEmb q : Fin p ↪ Fin (p+q))
  obtain ⟨R,mR,hR⟩ := exists_measurable_compression (Fin.natAddEmb p : Fin q ↪ Fin (p+q))
  refine ⟨L,R,mL,mR,fun x y i j => ?_⟩
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : k ∈ range (Fin.castAddEmb q : Fin p ↪ Fin (p+q))
  · obtain ⟨a,rfl⟩ := hk
    have out : Fin.castAddEmb q a ∉ range (Fin.natAddEmb p : Fin q ↪ Fin (p+q)) := by
      rintro ⟨b,h⟩
      have eq := congrArg Fin.val h
      change p+b.val=a.val at eq
      omega
    rw [hR y j _ out, inner_zero_right]
  · rw [hL x i k hk, inner_zero_left]

end Youden
