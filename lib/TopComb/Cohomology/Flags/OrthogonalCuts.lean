module

public import TopComb.Cohomology.Flags.LineCut
public import TopComb.Cohomology.Integral.CoefficientChange
public import TopComb.Cohomology.Generated
public import TopComb.Cohomology.Projective.LineProjection
public import TopComb.Cohomology.Singular

public section

/-!
# Orthogonality cuts

Impose orthogonality on two coordinates of a tuple of lines. The open
cover by nonzero tangential and normal projection transfers a nonvanishing
cup product to the resulting incidence space.

From the formalization of arXiv:2609.10402 (`papers/2609.10402`):
`TopologicalFLM/FlagOrthogonalCuts.lean`.
-/

noncomputable section
namespace TopComb.Geometry.LineConfigurations
open CategoryTheory MonoidalCategory ContinuousMap Postnikov IntegralCup
open scoped InnerProductSpace

abbrev Config (N m : ℕ) (R : Fin m → Fin m → Prop) :=
  {p : Fin m → ComplexLines N // ∀ i j, R i j → (p j).submodule ≤ (p i).submoduleᗮ}

/-- The inclusion of an incidence space into the Cartesian product of lines. -/
@[expose] def forget (N m : ℕ) (R : Fin m → Fin m → Prop) :
    C(Config N m R, Fin m → ComplexLines N) := ⟨Subtype.val,continuous_subtype_val⟩

variable {N m : ℕ} {R S : Fin m → Fin m → Prop}
@[expose] def line (i : Fin m) : C(Config N m R,ComplexLines N) :=
  ⟨fun p => p.val i, (continuous_apply i).comp continuous_subtype_val⟩

@[expose] def cls (R : Fin m → Fin m → Prop) (x : IH (ComplexLines N) 2) (i : Fin m) : IH (Config N m R) 2 :=
  pull (line i) integers 2 x

variable [Nonempty (ComplexLines N)]
variable (i j : Fin m)
private abbrev good (R : Fin m → Fin m → Prop) := LineCut.across (line (N := N) (R := R) i) (line j)

/-- The normal projection moves the tuple onto the extra incidence condition.
The previously imposed conditions are preserved if all old neighbours of the
moving line are also orthogonal to the pivot. -/
private def cutMap (hij : i ≠ j) (outgoing : ∀ v, ¬ R j v)
    (neighbors : ∀ u, R u j → R u i)
    (edges : ∀ u v, S u v → R u v ∨ u=i ∧ v=j) :
    C(good (N := N) i j R, Config N m S) := by
  let A := line (N := N) (R := R) i
  let B := line (N := N) (R := R) j
  let L := LineCut.normalLine A B
  let f (p : good (N := N) i j R) : Fin m → ComplexLines N := Function.update p.val.val j (L p)
  refine ⟨fun p => ⟨f p, fun u v h => ?_⟩,
    ((continuous_subtype_val.comp continuous_subtype_val).update j L.continuous).subtype_mk _⟩
  rcases edges u v h with h | ⟨rfl,rfl⟩
  · have hu : u ≠ j := fun he => outgoing v (he ▸ h)
    by_cases hv : v=j
    · subst v
      simp only [f,Function.update_self,Function.update_of_ne hu]
      exact (LineCut.normal_le_sup A B p).trans
        (sup_le (p.val.property _ _ (neighbors _ h)) (p.val.property _ _ h))
    · simp only [f, Function.update_of_ne hu, Function.update_of_ne hv]
      exact p.val.property u v h
  · simp only [f, Function.update_self, Function.update_of_ne hij]
    exact LineCut.normal_le A B p

private theorem cut_coordinate (hij : i ≠ j) (outgoing : ∀ v, ¬ R j v)
    (neighbors : ∀ u, R u j → R u i)
    (edges : ∀ u v, S u v → R u v ∨ u=i ∧ v=j) (k : Fin m) :
    ((line (N := N) (R := R) k).comp (subtypeVal (good i j R))).Homotopic
      ((line (R := S) k).comp (cutMap i j hij outgoing neighbors edges)) := by
  by_cases hk : k=j
  · subst k
    convert LineCut.homotopic_normal (line (N := N) (R := R) i) (line j) using 2
    ext z : 1
    exact Function.update_self _ _ _
  · have h : (line k).comp (cutMap (N := N) i j hij outgoing neighbors edges) =
        (line k).comp (subtypeVal (good i j R)) := by
      ext z : 1
      exact Function.update_of_ne hk _ _
    rw [h]

/-- A class on the Cartesian product that vanishes after imposing the new
orthogonality condition is annihilated, on the old incidence space, by the
difference of the two coordinate classes. -/
theorem cut_difference {M : Coeff} (x : IH (ComplexLines N) 2) {q : ℕ}
    (z : H (Fin m → ComplexLines N) M q)
    (hij : i ≠ j) (outgoing : ∀ v, ¬ R j v) (neighbors : ∀ u, R u j → R u i)
    (edges : ∀ u v, S u v → R u v ∨ u=i ∧ v=j)
    (hz : pull (forget N m S) M q z = 0) :
    cup (λ_ M).hom rfl
      (cls R x j - cls R x i) (pull (forget N m R) M q z) = 0 := by
  let A := line (N := N) (R := R) i
  let B := line (N := N) (R := R) j
  let U := LineCut.across A B
  let V := LineCut.along A B
  let f := cutMap (N := N) i j hij outgoing neighbors edges
  have hom : ((forget N m R).comp (subtypeVal U)).Homotopic
      ((forget N m S).comp f) := by
    convert Homotopic.pi (cut_coordinate i j hij outgoing neighbors edges) using 1 <;> rfl
  apply zero_of_open_cover (LineCut.isOpen_along A B) (LineCut.isOpen_across A B)
    ((Set.union_comm _ _).trans (LineCut.covers A B))
  · rw [map_sub]
    apply sub_eq_zero.mpr
    change pull _ integers 2 (pull B integers 2 x) = pull _ integers 2 (pull A integers 2 x)
    rw [←pull_comp, ←pull_comp, pull_homotopic (LineCut.homotopic_along A B)]
  · rw [←pull_comp, pull_homotopic hom, pull_comp, hz, map_zero]

/-- The old monomial loses one pivot factor when the new orthogonality
condition is imposed. Nilpotence on the other coordinate kills the error term. -/
theorem cut_monomial {M : Coeff} (g : integers ⟶ M) (c : ℤ) (x : IH (ComplexLines N) 2) (d e : Fin m → ℕ)
    (hij : i ≠ j) (outgoing : ∀ v, ¬ R j v) (neighbors : ∀ u, R u j → R u i)
    (edges : ∀ u v, S u v → R u v ∨ u=i ∧ v=j)
    (hi : d i=e i+1) (ho : ∀ k, k ≠ i → d k=e k)
    (nilj : act (cls R x j)^(e j+1) = 0) (h : changeCoeff g _ (c • monomial (cls R x) d) ≠ 0) :
    changeCoeff g _ (c • monomial (cls S x) e) ≠ 0 := by
  intro hz
  let a := cls R x
  let f := cutMap (N := N) i j hij outgoing neighbors edges
  let A := line (N := N) (R := R) i
  let B := line (N := N) (R := R) j
  let U := LineCut.across A B
  let V := LineCut.along A B
  have hU : pull (subtypeVal U) M _ (changeCoeff g _ (c • monomial a e)) = 0 := by
    have eq (k : Fin m) : pull (subtypeVal U) integers 2 (a k) = pull f integers 2 (cls S x k) := by
      change pull _ integers 2 (pull _ integers 2 x) = pull _ integers 2 (pull _ integers 2 x)
      rw [←pull_comp, ←pull_comp, pull_homotopic (cut_coordinate i j hij outgoing neighbors edges k)]
    rw [change_pull, map_zsmul, monomial_map, show (fun k => pull (subtypeVal U) integers 2 (a k)) =
      (fun k => pull f integers 2 (cls S x k)) from funext eq, ←monomial_map, ←map_zsmul, ←change_pull, hz, map_zero]
  have hV : pull (subtypeVal V) integers 2 (a i - a j) = 0 := by
    rw [map_sub]
    apply sub_eq_zero.mpr
    change pull _ integers 2 (pull A integers 2 x) = pull _ integers 2 (pull B integers 2 x)
    rw [←pull_comp, ←pull_comp, pull_homotopic (LineCut.homotopic_along A B)]
  have deg : 2 + 2*(indices e).length = 2*(indices d).length := by
    have hd : d = fun k => e k + if k=i then 1 else 0 := by
      funext k
      by_cases he : k=i
      · subst k; simpa using hi
      · simp [ho k he,he]
    rw [indices_length, indices_length, hd, Finset.sum_add_distrib]
    simp; omega
  have nil : act (a j) * monomialOp a e = 0 := by
    let d' := Function.update e j (e j+1)
    rw [← op_increment a e d' j (Function.update_self ..) (fun k hk => Function.update_of_ne hk ..)]
    exact op_zero_of_factor a d' j (by simpa [d',a] using nilj)
  have he : prod deg (a i-a j) (c • monomial a e) = c • monomial a d := by
    apply act_injective
    rw [act_prod,act_sub,act_zsmul,act_zsmul,act_monomial,act_monomial,mul_smul_comm,
      sub_mul,nil,sub_zero,op_increment a e d i hi ho]
  apply h
  rw [←he,change_prod_right]
  exact zero_of_open_cover (LineCut.isOpen_along A B) (LineCut.isOpen_across A B)
    ((Set.union_comm _ _).trans (LineCut.covers A B)) deg (a i-a j) _ hV hU

end TopComb.Geometry.LineConfigurations
