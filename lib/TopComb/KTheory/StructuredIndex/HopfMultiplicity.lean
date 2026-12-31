module

public import TopComb.KTheory.StructuredIndex.BottCoefficients
public import TopComb.KTheory.StructuredIndex.HopfCharacterFormula

/-!
# The index for the quaternionic Hopf bundle in the representation ring

Let `H` be the quaternionic Hopf bundle on the sphere for `ℂ²` with the involution `y ↦ -y`, and let
`p` be the Hopf map from the space of lines of `ℂ⁴`. The index of `p*(H - H_∞)` in degree `n` is the
second difference of the representations on the homogeneous polynomials. For odd `n` it is the
integer `n + 2` in the representation ring of the group of order two
(`TopComb.HopfSpace.exists_pointIndex_hopfLineClass`).
-/

@[expose] public section

noncomputable section

open TauCeti Filter
open scoped Classical

namespace TopComb.HopfSpace

open EquivariantThom UnitSphere BurnsideRing ContinuousBundle PoleSphere EquivariantStable
  ExteriorCharacters

/-- The dimension of the space of the homogeneous polynomials of degree `m` on `ℂ⁴`. -/
theorem character_polynomials_one (m : ℕ) :
    (scalarRep TwoGroup (UnitSphere HopfSpace) m).character 1 = ((3 + m).choose 3 : ℕ) := by
  rw [character_scalarRep m 1 basis (fun _ ↦ 1) (fun j ↦ by rw [one_smul, one_smul]),
    ← coeff_prod_powerSeries, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h : powerSeries (1 : ℂ) = PowerSeries.mk 1 := by
    ext n
    simp [powerSeries]
  rw [h, PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.coeff_mk]

theorem choose_second_difference (k : ℕ) : (3 + (k + 2)).choose 3 + (3 + k).choose 3 =
    2 * (3 + (k + 1)).choose 3 + (k + 3) := by
  have h (n : ℕ) : (n + 1).choose 3 = n.choose 2 + n.choose 3 := Nat.choose_succ_succ n 2
  have h' (n : ℕ) : (n + 1).choose 2 = n + n.choose 2 := by
    rw [Nat.choose_succ_succ n 1, Nat.choose_one_right]
  have h1 := h (3 + k + 1)
  have h2 := h (3 + k)
  have h3 := h' (3 + k)
  rw [show 3 + (k + 2) = 3 + k + 1 + 1 by ring, show 3 + (k + 1) = 3 + k + 1 by ring]
  omega

/-- **The second difference of the homogeneous polynomials** on `ℂ⁴` in odd degree `n` is the
integer `n + 2` in the representation ring. -/
theorem scalarRep_second_difference {n : ℕ} (hn : Odd n) :
    (SplitK0.of (scalarRep TwoGroup (UnitSphere HopfSpace) (n + 1)) +
      SplitK0.of (scalarRep TwoGroup (UnitSphere HopfSpace) (n - 1)) -
      (SplitK0.of (scalarRep TwoGroup (UnitSphere HopfSpace) n) +
        SplitK0.of (scalarRep TwoGroup (UnitSphere HopfSpace) n)) : repRing ℂ TwoGroup) =
      ((n + 2 : ℕ) : repRing ℂ TwoGroup) := by
  refine repRingCharacter_injective (funext fun g ↦ ?_)
  change atElement ℂ g _ = atElement ℂ g _
  rw [map_natCast, map_sub, map_add, map_add, atElement_of, atElement_of, atElement_of]
  rcases g.eq_one_or with rfl | rfl
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := hn.pos; omega⟩
    rw [character_polynomials_one, character_polynomials_one, character_polynomials_one,
      Nat.add_sub_cancel]
    have h := choose_second_difference k
    have h1 : (((3 + (k + 2)).choose 3 + (3 + k).choose 3 : ℕ) : ℂ) =
      ((2 * (3 + (k + 1)).choose 3 + (k + 3) : ℕ) : ℂ) := by rw [h]
    push_cast at h1 ⊢
    linear_combination h1
  · rw [character_polynomials, character_polynomials, character_polynomials]
    have h := polyCharacter_second_difference hn
    have h1 : ((polyCharacter (n + 1) + polyCharacter (n - 1) - 2 * polyCharacter n : ℤ) : ℂ) =
      ((n + 2 : ℤ) : ℂ) := by rw [h]
    push_cast at h1 ⊢
    linear_combination h1

/-- The index over the point of a class on the space of the lines. -/
def pointIndex : ContinuousK TwoGroup (ProjSpace HopfSpace) →+
    Germ (atTop : Filter ℕ) (ContinuousK TwoGroup PUnit.{1}) :=
  (indexK (UnitSphere HopfSpace)).comp (pullContinuousK
    (baseSnd TwoGroup PUnit.{1} (ProjSpace HopfSpace)) continuous_baseSnd).toAddMonoidHom

/-- The class `p*(H - H_∞)` on the space of the lines. -/
def hopfLineClass : ContinuousK TwoGroup (ProjSpace HopfSpace) :=
  pullContinuousK hopfMap continuous_hopfMap (reduced hopfClass)

theorem hopfLineClass_eq : hopfLineClass =
    pullContinuousK hopfMap continuous_hopfMap hopfClass -
      pullContinuousK (constPlus (ProjSpace HopfSpace) SignSpace) (continuous_constPlus _ _)
        hopfClass := by
  rw [hopfLineClass, reduced, map_sub]
  congr 1
  exact (pullContinuousK_comp hopfMap continuous_hopfMap
    (constPlus (PoleSphere SignSpace) SignSpace) (continuous_constPlus _ _) hopfClass).symm

/-- **The index of the class `p*(H - H_∞)`** is `n + 2` for odd `n`. -/
theorem exists_pointIndex_hopfLineClass : ∃ a : ℕ → ContinuousK TwoGroup PUnit.{1},
    pointIndex hopfLineClass = (a : Germ (atTop : Filter ℕ) _) ∧
      ∀ n, Odd n → a n = ((n + 2 : ℕ) : ContinuousK TwoGroup PUnit.{1}) := by
  let R (m : ℕ) : repRing ℂ TwoGroup :=
    SplitK0.of (scalarRep TwoGroup (UnitSphere HopfSpace) m)
  refine ⟨fun n ↦ productBundleK TwoGroup PUnit.{1} (R (n + 1) + R (n - 1) - (R n + R n)), ?_,
    fun n hn ↦ ?_⟩
  · have h1 : pointIndex SphereField.self.lineClass = _ := SphereField.indexK_self
    have h2 : pointIndex SphereField.quat.lineClass = _ := SphereField.indexK_quat
    have h3 (e : UnitSphere HopfSpace) (he : ∀ g : TwoGroup, g • e = e) :
      pointIndex (SphereField.const e he).lineClass = _ := SphereField.indexK_const e he
    rw [hopfLineClass_eq, pull_hopfClass, pull_constPlus_hopfClass, map_sub, map_add, map_add, h1,
      h2, h3, h3]
    refine congrArg (Germ.ofFun (l := (atTop : Filter ℕ))) (funext fun n ↦ ?_)
    have h (m : ℕ) : productBundleK TwoGroup PUnit.{1} (R m) = _ := productBundleK_of _ _ _
    rw [map_sub, map_add, map_add, h, h, h]
  · dsimp only
    rw [scalarRep_second_difference hn, map_natCast]

end TopComb.HopfSpace
