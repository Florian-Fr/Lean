module

public import Mathlib.Algebra.Homology.Refinements
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution

@[expose] public section

/-!
# The obstruction cocycle in degree `n+1`

Given a partial chain map `s` from `P` to `C` through degree `n`, the composite
of the next boundary and `s n` takes values in the cycles of `C`. Projecting
to homology gives a cocycle with coefficients in `Hₙ(C)`. If it is a
coboundary, the degree-`n` component can be corrected by a cycle so that the
comparison extends one more degree.
-/

noncomputable section

open CategoryTheory Limits HomologicalComplex

namespace TopComb.Volovikov

variable {A : Type*} [Category* A] [Abelian A] {P C : ChainComplex A ℕ}
  {n : ℕ} (hn : 0 < n) (s : ∀ i, P.X i ⟶ C.X i)
  (hs : ∀ i, i < n → s (i+1) ≫ C.d (i+1) i = P.d (i+1) i ≫ s i)

/-- The next boundary defines a cycle in the target. -/
def primaryCycle :
    P.X (n+1) ⟶ C.cycles n :=
  C.liftCycles (P.d (n+1) n ≫ s n) (n-1) ((ComplexShape.down ℕ).next_eq'
    (show (ComplexShape.down ℕ).Rel n (n-1) from by change n-1+1 = n; omega)) (by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [Nat.succ_sub_one, Category.assoc, hs j (Nat.lt_succ_self j), ← Category.assoc,
        P.d_comp_d, zero_comp])

@[reassoc (attr := simp)]
theorem primaryCycle_iCycles :
    primaryCycle hn s hs ≫ C.iCycles n = P.d (n+1) n ≫ s n :=
  C.liftCycles_i _ _ _ _

/-- The boundary of a boundary is zero, already before taking the homology class. -/
@[reassoc (attr := simp)]
theorem d_primaryCycle : P.d (n+2) (n+1) ≫ primaryCycle hn s hs = 0 := by
  rw [← cancel_mono (C.iCycles n), Category.assoc, primaryCycle_iCycles, ← Category.assoc,
    P.d_comp_d, zero_comp, zero_comp]

/-- The primary obstruction is a cocycle with coefficients in the homology
of the target. -/
theorem primaryObstruction_cocycle :
    P.d (n+2) (n+1) ≫ primaryCycle hn s hs ≫ C.homologyπ n = 0 := by
  rw [← Category.assoc, d_primaryCycle, zero_comp]

/-- If the obstruction cocycle is a coboundary, lift its primitive to cycles
and realize the remaining difference as a boundary, using projectivity twice. -/
theorem exists_primary_correction [∀ i, Projective (P.X i)]
    (hc : ∃ a : P.X n ⟶ C.homology n,
      primaryCycle hn s hs ≫ C.homologyπ n = P.d (n+1) n ≫ a) :
    ∃ (b : P.X n ⟶ C.cycles n) (t : P.X (n+1) ⟶ C.X (n+1)),
      P.d (n+1) n ≫ s n = P.d (n+1) n ≫ b ≫ C.iCycles n + t ≫ C.d (n+1) n := by
  obtain ⟨a, ha⟩ := hc
  let b := Projective.factorThru a (C.homologyπ n)
  have hb : b ≫ C.homologyπ n = a := Projective.factorThru_comp _ _
  have he : primaryCycle hn s hs ≫ C.homologyπ n =
      (P.d (n+1) n ≫ b) ≫ C.homologyπ n := by rw [ha, Category.assoc, hb]
  obtain ⟨Q, q, hq, t, ht⟩ := (C.comp_homologyπ_eq_iff_up_to_refinements (n+1) n
    ((ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel (n+1) n from rfl))
      _ _).mp he
  let u := Projective.factorThru (𝟙 (P.X (n+1))) q
  have hu : u ≫ q = 𝟙 _ := Projective.factorThru_comp _ _
  have h := congrArg (fun w : Q ⟶ C.cycles n => (u ≫ w) ≫ C.iCycles n) ht
  rw [← Category.assoc u, hu, Category.id_comp, primaryCycle_iCycles,
    Preadditive.comp_add, ← Category.assoc u q, hu, Category.id_comp, Preadditive.add_comp,
    Category.assoc, Category.assoc u, Category.assoc t, toCycles_i] at h
  exact ⟨b, u ≫ t, by rw [Category.assoc u]; exact h⟩

end TopComb.Volovikov
