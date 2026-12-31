import RandomThresholds.FlagUpperExact
namespace RandomThresholds.PlanarEnumeration
open Finset RandomThresholds.Pruning RandomThresholds.IrredFormalSingularity
open RandomThresholds.IrredSubcriticalValue RandomThresholds.IrredAmbientStability
variable {V : Type} [LinearOrder V] [Fintype V]

theorem blockCount_actual_le [Fintype (OrderedShape V)] (n : ℕ) :
    (blockCount (shapeWeight (V:=V)) n:ℝ) ≤ classCoeff n := by
  have hcard : blockCount (shapeWeight (V:=V)) n=Nat.card {q : OrderedShape V // shapeWeight q=n+1} := by
    unfold blockCount
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [hcard]
  by_cases hsize : n+4≤Nat.card V
  · have he := stable_count (V:=V) (n+1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at he
    rw [he]
    exact le_rfl
  · have hz : Nat.card {q : OrderedShape V // shapeWeight q=n+1}=0 := by
      apply Nat.card_eq_zero.mpr
      apply Or.inl
      constructor
      rintro ⟨q,hq⟩
      unfold shapeWeight IrredBlock.weight at hq
      have hV := Set.ncard_le_card (shapeRepresentative q).block.sphere.vertices
      omega
    rw [hz]
    unfold classCoeff; positivity

/-- Actual marked rooted spherical triangulations satisfy the sharp
irreducible block entropy bound; the numerical series is now discharged
by the genuine geometry-derived irreducible enumeration. -/
theorem actual_marked_class_card_bound [Fintype (OrderedShape V)]
    {t : ℝ} (ht : 0<t) (ht' : t<1/2) (J : ℕ) :
    (Nat.card (MarkedClass V J):ℝ) ≤
      ((2*J+1:ℕ):ℝ) * ((64/27)^(2*J) / (fuseZ t)^(Nat.card V-3) *
        2^(2*J) * ((Fintype.card (Finset V):ℝ)+2)^(6*J)) := by
  apply actual_marked_class_card_le_from_Fusy classCoeff (fun _ => by unfold classCoeff; positivity)
    (blockCount_actual_le (V:=V)) ht ht' (r:=4/27)
  · have h := fuseZ_gap t ht.le
    have hp : 0<1-2*t := by linarith
    have hpos : 0<(1-2*t)^2*(t+4)/(27*(1+t)^3) := by positivity
    linarith
  · have h := (exact_irred_values RandomThresholds.actual_root_composition (t:=1/2) (by norm_num) (by norm_num)).1
    rwa [fuseZ_critical] at h
  · intro u hu hu'
    exact (exact_irred_values RandomThresholds.actual_root_composition hu hu'.le).2.1

#print axioms actual_marked_class_card_bound
end RandomThresholds.PlanarEnumeration
