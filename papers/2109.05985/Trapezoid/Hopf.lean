module

public import Trapezoid.Binary
public import Trapezoid.HopfDescent
public import TopComb.Cohomology.Projective.Detection
public import TopComb.Cohomology.DoubleCover.Product
public import TopComb.Cohomology.ModTwo.BinomialCupPower

@[expose] public section

/-! # Hopf's zero theorem for maps odd in both sphere factors -/

noncomputable section
namespace Trapezoid

open TopComb TopComb.Examples TopComb.Geometry

/-- An odd map from Sᵐ to ℝᵐ has a zero in every dimension, including zero. -/
theorem oddSphere_zero {m : ℕ} (F : C(Sphere m, E m)) (ho : ∀ x, F (-x) = -F x) :
    ∃ x, F x = 0 := by
  cases m with
  | zero => exact ⟨(sphere_nonempty 0).some, Subsingleton.elim _ _⟩
  | succ m =>
    by_contra! hn
    have hd := sphere_obstruction (indexLE_of_nonzero (τ := antipode (m+1)) F hn ho)
    omega

/-- The first Stiefel–Whitney class of a separately odd sphere map pulls
back to the sum of the two projective generators. -/
theorem biOdd_pullback {m q n : ℕ} (f : C(Sphere m × Sphere q, Sphere n))
    (hl : ∀ x y, f (-x,y) = -f (x,y)) (hr : ∀ x y, f (x,-y) = -f (x,y)) :
    ∃ g : C(RP m × RP q, RP n), Postnikov.pull g Height.R 1 (antipodalClass n) =
      Postnikov.pull ContinuousMap.fst Height.R 1 (antipodalClass m) +
      Postnikov.pull ContinuousMap.snd Height.R 1 (antipodalClass q) := by
  obtain ⟨g, hg⟩ := descendOddTwo f hl hr
  refine ⟨g, Height.DoubleCover.w₁_product_pullback (antipodal_principal m) (antipodal_principal q)
    (antipodal_principal n) f g hg ?_ ?_⟩
  · simpa only [TauCeti.Sphere.neg_one_smul] using hl
  · simpa only [TauCeti.Sphere.neg_one_smul] using hr

private theorem hopf_of_odd {m q n : ℕ} (dim : n = m+q) (odd : Odd ((m+q).choose m))
    (F : Sphere m × Sphere q → E n) (hF : Continuous F)
    (hl : ∀ x y, F (-x,y) = -F (x,y)) (hr : ∀ x y, F (x,-y) = -F (x,y)) : ∃ z, F z = 0 := by
  cases m with
  | zero =>
    rw [Nat.zero_add] at dim
    subst n
    let x := (sphere_nonempty 0).some
    obtain ⟨y, hy⟩ := oddSphere_zero (⟨fun y => F (x,y), hF.comp (continuous_const.prodMk continuous_id)⟩ :
      C(Sphere q, E q)) (hr x)
    exact ⟨(x,y), hy⟩
  | succ i =>
    cases q with
    | zero =>
      subst n
      let y := (sphere_nonempty 0).some
      obtain ⟨x, hx⟩ := oddSphere_zero (⟨fun x => F (x,y), hF.comp (continuous_id.prodMk continuous_const)⟩ :
        C(Sphere (i+1), E (i+1))) (fun x => hl x y)
      exact ⟨(x,y), hx⟩
    | succ j =>
      subst n
      by_contra! hn
      let f : C(Sphere (i+1) × Sphere (j+1), E ((i+1+j)+1)) := ⟨F, hF⟩
      obtain ⟨g, pull⟩ := biOdd_pullback (normalizedMap f hn)
        (fun x y => normalizedMap_neg f hn (hl x y)) (fun x y => normalizedMap_neg f hn (hr x y))
      have top (k : ℕ) := (antipodal_power_iff (k+1) k).mpr (Nat.lt_succ_self _)
      have van (k : ℕ) : Height.power (antipodalClass k) k = 0 := by
        by_contra h
        exact (Nat.lt_irrefl _) ((antipodal_power_iff k k).mp h)
      apply Height.binomial_product_power _ _ i j (top i) (van (i+1)) (top j) (van (j+1)) odd
      rw [← pull, ← height_map, van, map_zero]

/-- **Lemma 6 (Hopf).** If m and q share no binary digit 1, every continuous
map Sᵐ × Sᑫ → ℝᵐ⁺ᑫ that is odd in each variable has a zero. -/
theorem hopf {m q : ℕ} (hbits : DisjointBits m q) (F : Sphere m × Sphere q → E (m+q))
    (hF : Continuous F) (hl : ∀ x y, F (-x,y) = -F (x,y)) (hr : ∀ x y, F (x,-y) = -F (x,y)) :
    ∃ z, F z = 0 := hopf_of_odd rfl hbits.odd_choose F hF hl hr

/-- The ordered configuration space of two distinct points. -/
abbrev F₂ (X : Type*) := {p : X × X // p.1 ≠ p.2}

/-- The involution of the ordered configuration space. -/
def swap {X : Type*} (p : F₂ X) : F₂ X := ⟨p.val.swap, p.property.symm⟩

/-- **Corollary 7.** Restriction along an equivariant sphere map in the ordered
configuration space suffices. An equivariant embedding in particular supplies
such a continuous map. -/
theorem cor7 {X : Type*} [TopologicalSpace X] {m q : ℕ} (hbits : DisjointBits m q)
    (e : Sphere m → F₂ X) (he : Continuous e) (hswap : ∀ x, e (-x) = swap (e x))
    (F : F₂ X × Sphere q → E (m+q)) (hF : Continuous F)
    (hl : ∀ a y, F (swap a,y) = -F (a,y)) (hr : ∀ a y, F (a,-y) = -F (a,y)) :
    ∃ z, F z = 0 := by
  obtain ⟨⟨x,y⟩, h⟩ := hopf hbits (fun p => F (e p.1,p.2))
    (hF.comp ((he.comp continuous_fst).prodMk continuous_snd))
    (fun x y => by simpa only [hswap] using hl (e x) y) (fun x y => hr (e x) y)
  exact ⟨(e x,y), h⟩

end Trapezoid
