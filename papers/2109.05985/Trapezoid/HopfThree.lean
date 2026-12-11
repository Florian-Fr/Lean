module

public import Trapezoid.Hopf
public import Trapezoid.TripleCover
public import Trapezoid.TriplePower

/-! # The three-factor Hopf zero theorem -/

public section

noncomputable section
namespace Trapezoid

open TopComb TopComb.Examples TopComb.Geometry

/-- The projective direction of a separately odd map on three spheres detects
the sum of the three canonical characteristic classes. -/
theorem triOdd_pullback {m p q n : ℕ} (f : C(Sphere m × Sphere p × Sphere q, Sphere n))
    (h₁ : ∀ x y z, f (-x,y,z) = -f (x,y,z)) (h₂ : ∀ x y z, f (x,-y,z) = -f (x,y,z))
    (h₃ : ∀ x y z, f (x,y,-z) = -f (x,y,z)) :
    ∃ g : C(RP m × RP p × RP q, RP n), Postnikov.pull g Height.R 1 (antipodalClass n) =
      Postnikov.pull ContinuousMap.fst Height.R 1 (antipodalClass m) +
        (Postnikov.pull (ContinuousMap.fst.comp ContinuousMap.snd) Height.R 1 (antipodalClass p) +
         Postnikov.pull (ContinuousMap.snd.comp ContinuousMap.snd) Height.R 1 (antipodalClass q)) := by
  obtain ⟨g,hg⟩ := descendOddThree f h₁ h₂ h₃
  refine ⟨g, w₁_triple_pullback (antipodal_principal m) (antipodal_principal p) (antipodal_principal q)
    (antipodal_principal n) f g hg ?_ ?_ ?_⟩
  · simpa only [TauCeti.Sphere.neg_one_smul] using h₁
  · simpa only [TauCeti.Sphere.neg_one_smul] using h₂
  · simpa only [TauCeti.Sphere.neg_one_smul] using h₃

private theorem hopf3_of_dim {m p q n : ℕ} (dim : n = m+p+q)
    (hmp : DisjointBits m p) (hmq : DisjointBits m q) (hpq : DisjointBits p q)
    (F : Sphere m × Sphere p × Sphere q → E n) (hF : Continuous F)
    (h₁ : ∀ x y z, F (-x,y,z) = -F (x,y,z)) (h₂ : ∀ x y z, F (x,-y,z) = -F (x,y,z))
    (h₃ : ∀ x y z, F (x,y,-z) = -F (x,y,z)) : ∃ w, F w = 0 := by
  let pole := (sphere_nonempty 0).some
  cases m with
  | zero =>
    rw [Nat.zero_add] at dim
    subst n
    obtain ⟨⟨y,z⟩,h⟩ := hopf hpq (fun w => F (pole,w)) (hF.comp (continuous_const.prodMk continuous_id))
      (h₂ pole) (h₃ pole)
    exact ⟨(pole,y,z),h⟩
  | succ m =>
    cases p with
    | zero =>
      subst n
      obtain ⟨⟨x,z⟩,h⟩ := hopf hmq (fun w => F (w.1,pole,w.2))
        (hF.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
        (fun x z => h₁ x pole z) (fun x z => h₃ x pole z)
      exact ⟨(x,pole,z),h⟩
    | succ p =>
      cases q with
      | zero =>
        subst n
        obtain ⟨⟨x,y⟩,h⟩ := hopf hmp (fun w => F (w.1,w.2,pole))
          (hF.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))
          (fun x y => h₁ x y pole) (fun x y => h₂ x y pole)
        exact ⟨(x,y,pole),h⟩
      | succ q =>
        subst n
        by_contra! hn
        let f : C(Sphere (m+1) × Sphere (p+1) × Sphere (q+1), E ((m+1+(p+1)+q)+1)) := ⟨F,hF⟩
        obtain ⟨g,hg⟩ := triOdd_pullback (normalizedMap f hn)
          (fun x y z => normalizedMap_neg f hn (h₁ x y z))
          (fun x y z => normalizedMap_neg f hn (h₂ x y z))
          (fun x y z => normalizedMap_neg f hn (h₃ x y z))
        have bits := (DisjointBits.add_left hmp.symm hmq.symm hpq).symm
        have bound := triple_projective_bound m p q _ hpq.odd_choose bits.odd_choose g hg
        omega

/-- **Three-factor Hopf lemma.** If the dimensions have pairwise disjoint binary
supports, a continuous map to Euclidean space of the sum of their dimensions that
is odd in each sphere argument has a zero. This includes zero-dimensional spheres. -/
theorem hopf3 {m p q : ℕ} (hmp : DisjointBits m p) (hmq : DisjointBits m q)
    (hpq : DisjointBits p q) (F : Sphere m × Sphere p × Sphere q → E (m+p+q)) (hF : Continuous F)
    (h₁ : ∀ x y z, F (-x,y,z) = -F (x,y,z)) (h₂ : ∀ x y z, F (x,-y,z) = -F (x,y,z))
    (h₃ : ∀ x y z, F (x,y,-z) = -F (x,y,z)) : ∃ w, F w = 0 :=
  hopf3_of_dim rfl hmp hmq hpq F hF h₁ h₂ h₃

end Trapezoid
