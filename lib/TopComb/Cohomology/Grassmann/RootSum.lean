module

public import TopComb.Cohomology.Grassmann.Vandermonde
public import TopComb.Cohomology.Grassmann.RectangleTest
public import TopComb.Cohomology.Flags.OrthogonalFlags
import all TopComb.Cohomology.Integral.Monomials
import all TopComb.Cohomology.Grassmann.Vandermonde
public import TopComb.Cohomology.Flags.OrthogonalCuts
public import TopComb.Cohomology.Generated
public import TopComb.Cohomology.Projective.LineProjection
public import TopComb.Cohomology.Singular

public section

/-!
# The sum of the coordinate hyperplane classes

The sum of the coordinate hyperplane classes has its Grassmannian top
power on the space of ordered orthogonal lines. The complementary staircase
and the Vandermonde test isolate a nonzero integral multiple of a product
of projective fundamental classes.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/GrassmannRootSum.lean`.
-/

noncomputable section
namespace TopComb.Geometry.LineConfigurations
open CategoryTheory MonoidalCategory ContinuousMap IntegralCup Postnikov
open scoped IsMulCommutative
attribute [local instance 1500] ModuleCat.instLinear

private theorem axis_product {X : Type} [TopologicalSpace X] {m : ℕ}
    (a : Fin m → IH X 2) (w : Fin m → ℕ) :
    ((∏ i, axis a i ^ w i : axisRing a) : operators X) = act (monomial a w) := by
  rw [act_monomial,monomialOp,←Fin.prod_ofFn]
  exact (map_list_prod (axisRing a).subtype.toMonoidHom _).trans (by rw [List.map_ofFn]; rfl)

private theorem axis_power_sum {X : Type} [TopologicalSpace X] {m : ℕ} (a : Fin m → IH X 2) (e : ℕ) :
    ((∑ i, axis a i ^ e : axisRing a) : operators X) = act (∑ i, powerClass (a i) e) := by
  change (axisRing a).subtype.toAddMonoidHom (∑ i, axis a i ^ e) = actHom (2*e) (∑ i, powerClass (a i) e)
  rw [map_sum (axisRing a).subtype.toAddMonoidHom,map_sum (actHom (2*e))]
  exact Finset.sum_congr rfl fun i _ => (act_powerClass (a i) e).symm

/-- The power sum of the degree-two coordinate classes attains its full
rectangular exponent on the ordered orthogonal-line space when the corank
is a multiple of its weight. -/
theorem flag_power_sum_detected {D r s e : ℕ} (he : 0<e) (hN : e*s+r=D+1) (x : IH (ComplexLines (D+1)) 2)
    (nil : powerClass x (D+1)=0) (top : pairsNonzero (powerClass x D))
    {M : Coeff} (g : integers ⟶ M) (hg : Function.Injective g) (k : ℤ) (hk : k ≠ 0) :
    changeCoeff g _ (k • powerClass (∑ i : Fin r, powerClass (cls (· < ·) x i) e) (s*r)) ≠ 0 := by
  classical
  have : Nonempty (ComplexLines (D+1)) :=
    ((TauCeti.finiteGrassmannian.nonempty_iff_le (𝕜 := ℂ)).mpr (by omega : 1 ≤ D+1)).map
      (euclideanLinesHomeomorph _).symm
  let P := Fin r → ComplexLines (D+1)
  let a (i : Fin r) : IH P 2 := pull (coord i) integers 2 x
  let f : C(OrthogonalLines (D+1) r,P) := LineConfigurations.forget (D+1) r (· < ·)
  let pad := monomial a (fun i => i.val)
  let y := powerClass (∑ i, powerClass (a i) e) (s*r)
  let z := prod rfl pad (k • y)
  have hn (i : Fin r) : axis a i ^ (e*s+r) = 0 := by
    apply Subtype.ext
    change act (a i) ^ (e*s+r) = 0
    rw [hN, ←act_powerClass]
    change act (powerClass (pull _ integers 2 x) _) = 0
    rw [←powerClass_map,nil,map_zero,act_zero]
  obtain ⟨c,hc,he⟩ := Borel.power_sum_rectangle_evaluation e s r he (axis a) hn
  have htop := cartesian_top x D top r
  have hd : e*s+r-1=D := by omega
  rw [hd] at he
  intro hz
  have hroot : pull f M _ (changeCoeff g _ (k • y)) = 0 := by
    rw [change_pull,map_zsmul,powerClass_map,map_sum]
    have ea (i : Fin r) : pull f integers 2 (a i) = cls (· < ·) x i := by
      change pull f integers 2 (pull (coord i) integers 2 x) = _
      rw [←pull_comp]; rfl
    simpa only [powerClass_map,ea] using hz
  have hz' : pull f M _ (changeCoeff g _ z) = 0 := by
    rw [show z = prod rfl pad (k • y) from rfl,change_prod_right,natural_cup,hroot]
    simp [cup]
  have hvan := vandermonde_annihilates x g z hz'
  let v := ∏ i : Fin r, ∏ j ∈ Finset.Ioi i, (axis a j-axis a i)
  change VanishesAfter g ((v : operators P) * act z) at hvan
  have algebra := congrArg (fun v : axisRing a => (v : operators P)) he
  change (v : operators P) * ((∏ i, axis a i ^ i.val : axisRing a) : operators P) *
    (((∑ i, axis a i ^ e : axisRing a) : operators P) ^ (s*r)) =
      c • ((∏ i, axis a i ^ D : axisRing a) : operators P) at algebra
  rw [axis_product,axis_product,axis_power_sum,←act_powerClass] at algebra
  have hzop : (v : operators P) * act z = act ((k*c) • monomial a (fun _ => D)) := by
    rw [show z = prod rfl pad (k • y) from rfl,act_prod,act_zsmul,←mul_assoc,mul_smul_comm,
      algebra,←mul_smul,act_zsmul]
  rw [hzop,vanishesAfter_act] at hvan
  apply change_nonzero_of_pair _ _ g hg hvan
  obtain ⟨b,hb⟩ := htop
  exact ⟨b,by rw [map_zsmul]; exact mul_ne_zero (mul_ne_zero hk hc) hb⟩

/-- Let `x` be an integral projective hyperplane class detected by its top
power. On the incidence space of `r` mutually orthogonal lines in complex
`(r+s)`-space, the `r*s`-th power of the sum of the coordinate classes
has infinite order after every injective change of coefficients. -/
theorem root_sum_detected {D r s : ℕ} (hN : s+r=D+1) (x : IH (ComplexLines (D+1)) 2)
    (nil : powerClass x (D+1)=0) (top : pairsNonzero (powerClass x D))
    {M : Coeff} (g : integers ⟶ M) (hg : Function.Injective g) (k : ℤ) (hk : k ≠ 0) :
    changeCoeff g _ (k • powerClass (∑ i : Fin r, cls (· < ·) x i) (s*r)) ≠ 0 := by
  have one (u : IH (OrthogonalLines (D+1) r) 2) : powerClass u 1=u :=
    act_injective _ ((act_powerClass u 1).trans (pow_one _))
  have sum_eq : (∑ i : Fin r, powerClass (cls (· < ·) x i) 1) = ∑ i : Fin r, cls (· < ·) x i :=
    Finset.sum_congr rfl fun i _ => one _
  have h := flag_power_sum_detected (e := 1) (by decide)
    (by simpa only [one_mul] using hN) x nil top g hg k hk
  rw [sum_eq] at h
  exact h

/-- Existence of a common choice of hyperplane class for the rectangular power. -/
theorem exists_root_sum_detected {D r s : ℕ} (hN : s+r=D+1) :
    ∃ x : IH (ComplexLines (D+1)) 2, ∀ {M : Coeff} (g : integers ⟶ M), Function.Injective g →
      ∀ k : ℤ, k ≠ 0 →
        changeCoeff g _ (k • powerClass (∑ i : Fin r, cls (· < ·) x i) (s*r)) ≠ 0 := by
  obtain ⟨x,hn,ht⟩ := projective_top D
  exact ⟨x,root_sum_detected hN x hn ht⟩

end TopComb.Geometry.LineConfigurations
