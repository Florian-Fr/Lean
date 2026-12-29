module

public import TopComb.MixedHelly.Trace

/-! # Convex traces over binary cubes

Averkov and Weismantel, arXiv:1002.0948.
-/

@[expose] public section
noncomputable section
namespace TopComb.MixedHelly

open Finset AbstractConvexity


/-- Integer lattice coordinates. -/
abbrev Z (d : ℕ) := Fin d → ℤ

/-- Coordinatewise inclusion. -/
def lattice (d : ℕ) (z : Z d) : R d := fun i => z i

/-- Adjoin `d` lattice coordinates on the right. -/
def stack {X E : Type*} (f : X → E) (d : ℕ) : X × Z d → E × R d :=
  Prod.map f (lattice d)

/-- Corner labels. -/
abbrev Labels (d : ℕ) := Fin d → Bool

variable {d : ℕ}

/-- Integer point of the unit cube. -/
def corner (a : Labels d) : Z d := fun i => if a i then 1 else 0

theorem corner_inj : Function.Injective (corner (d := d)) := by
  intro a b h
  funext i
  have := congrFun h i
  unfold corner at this
  cases ha : a i <;> cases hb : b i <;> simp_all

theorem corner_mem (a : Labels d) : lattice d (corner a) ∈ Set.Icc (0 : R d) 1 := by
  constructor <;> intro i <;> simp [lattice,corner] <;> split <;> simp

theorem mem_corner {z : Z d} (hz : lattice d z ∈ Set.Icc (0 : R d) 1) :
    ∃ a, corner a = z := by
  refine ⟨fun i => decide (z i = 1),?_⟩
  funext i
  have h : (0 : ℝ) ≤ z i := hz.1 i
  have h' : (z i : ℝ) ≤ 1 := hz.2 i
  norm_cast at h h'
  simp [corner]
  split <;> omega

private theorem extreme {x y : R d} (hx : x ∈ Set.Icc (0 : R d) 1)
    (hy : y ∈ Set.Icc (0 : R d) 1) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hab : a+b=1) {c : Labels d} (he : a • x + b • y = lattice d (corner c)) :
    x = lattice d (corner c) := by
  funext i
  have h := congrFun he i
  have h0 : 0 ≤ x i := hx.1 i
  have h1 : x i ≤ 1 := hx.2 i
  have h2 : 0 ≤ y i := hy.1 i
  have h3 : y i ≤ 1 := hy.2 i
  cases hc : c i <;> simp [lattice,corner,hc] at h ⊢
  · exact le_antisymm (le_of_not_gt fun hp => by nlinarith [mul_pos ha hp]) h0
  · exact le_antisymm h1 (le_of_not_gt fun hp => by
      nlinarith [mul_pos ha (sub_pos.mpr hp),mul_nonneg hb (sub_nonneg.mpr h3)])

variable {X E : Type*} [AddCommGroup E] [Module ℝ E] {f : X → E}

/-- All fibers over corners are unrestricted except at `c`. -/
def lift (U : Set X) (c : Labels d) : Set (X × Z d) :=
  {p | (∃ a, corner a = p.2) ∧ (p.2 = corner c → p.1 ∈ U)}

theorem lift_mem {U : Set X} (hU : U ∈ (geom f).sets) (c : Labels d) :
    lift U c ∈ (geom (stack f d)).sets := by
  let B := convexHull ℝ (f '' U)
  let T := {p : E × R d | p.2 ∈ Set.Icc (0 : R d) 1 ∧
    (p.2 = lattice d (corner c) → p.1 ∈ B)}
  have ht : Convex ℝ T := by
    rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ a b ha hb hab
    rcases ha.eq_or_lt with ha | ha
    · subst a
      simp only [zero_add] at hab
      simpa [hab] using (show y ∈ T from ⟨hy,hy'⟩)
    rcases hb.eq_or_lt with hb | hb
    · subst b
      simp only [add_zero] at hab
      simpa [hab] using (show x ∈ T from ⟨hx,hx'⟩)
    refine ⟨convex_Icc (𝕜 := ℝ) _ _ hx hy ha.le hb.le hab,fun he =>
      convex_convexHull ℝ _ (hx' (extreme hx hy ha hb.le hab he))
        (hy' (extreme hy hx hb ha.le ((add_comm _ _).trans hab) ?_)) ha.le hb.le hab⟩
    rw [add_comm]
    exact he
  have hs : lift U c = stack f d ⁻¹' T := by
    ext ⟨x,z⟩
    change ((∃ a, corner a = z) ∧ (z = corner c → x ∈ U)) ↔
      lattice d z ∈ Set.Icc (0 : R d) 1 ∧ (lattice d z = lattice d (corner c) → f x ∈ B)
    constructor
    · rintro ⟨⟨a,rfl⟩,h⟩
      refine ⟨corner_mem a,fun he => subset_convexHull ℝ _ ⟨x,h ?_,rfl⟩⟩
      funext i
      exact_mod_cast (show (corner a i : ℝ) = corner c i from congrFun he i)
    · exact fun h => ⟨mem_corner h.1,fun he => hull_closed hU (h.2 (congrArg _ he))⟩
  rw [hs]
  exact trace_mem ht

end TopComb.MixedHelly
