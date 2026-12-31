import RandomThresholds.FiniteDecorationConvolution
import RandomThresholds.PlanarEnumerationBrownActual
import RandomThresholds.IrredFormalSingularity
import RandomThresholds.IrredAmbientStability
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open Finset PowerSeries
open scoped BigOperators Classical
namespace RandomThresholds.PlanarEnumeration
open ActualCanonicalRoles IrredFormalSingularity
variable (V : Type) [LinearOrder V] [Finite V]

abbrev RootSlot (q : OrderedShape V) := {t : Finset V // shapeValidExit (q,t)}

noncomputable instance rootSlotFintype (q : OrderedShape V) : Fintype (RootSlot V q) :=
  Fintype.ofFinite _

/-- Rooted irreducible block decorated at each actual nonroot triangular
exit by an arbitrary genuine ordered rooted disk, with exact total weight. -/
abbrev RootDecoration (n : ℕ) :=
  {p : Σ q : OrderedShape V, (RootSlot V q → RootedDiskClass V 0) //
    shapeWeight p.1 + (∑ t, diskClassInterior (p.2 t))=n}

abbrev RootDecorationAtWeight (q : OrderedShape V) (k : ℕ) :=
  {f : RootSlot V q → RootedDiskClass V 0 // ∑ i, diskClassInterior (f i)=k}

/-- Exact partition of the actual decoration by root block weight. -/
def rootDecoration_split (n : ℕ) :
    RootDecoration V n ≃
      Σ k : Fin (n+1), Σ q : {q : OrderedShape V // shapeWeight q=k.val},
        RootDecorationAtWeight V q.val (n-k.val) where
  toFun d := by
    have hd := d.property
    refine ⟨⟨shapeWeight d.val.1,by omega⟩,⟨d.val.1,rfl⟩,⟨d.val.2,?_⟩⟩
    change (∑ t, diskClassInterior (d.val.2 t)) = n-shapeWeight d.val.1
    omega
  invFun d := by
    refine ⟨⟨d.2.1.val,d.2.2.val⟩,?_⟩
    have hq := d.2.1.property
    have hf := d.2.2.property
    have hk := d.1.isLt
    change shapeWeight d.2.1.val + ∑ t, diskClassInterior (d.2.2.val t) = n
    omega
  left_inv d := by
    rfl
  right_inv d := by
    rcases d with ⟨⟨k,hk⟩,⟨q,hq⟩,f⟩
    change shapeWeight q=k at hq
    subst k
    rfl

theorem rootDecorationAtWeight_count (q : OrderedShape V) (k : ℕ)
    (hsize : k+5≤Nat.card V) :
    (Nat.card (RootDecorationAtWeight V q k):ℚ) =
      ((brownSeries 1)^(2*shapeWeight q+1)).coeff k := by
  apply weightedFunction_count (w:=fun b : RootedDiskClass V 0 => diskClassInterior b)
  · rw [← Nat.card_eq_fintype_card]
    exact shapeValidExit_card q
  · intro j hj
    exact rootedDisk_count_brown (V:=V) 0 j (by omega)

/-- The actual ordered root decoration has exactly the coefficient of
A I(X A²). The only input from ambient stabilization is the exact count
of each positive root-weight irreducible catalogue. -/
theorem rootDecoration_count (n : ℕ) (hsize : n+5≤Nat.card V)
    (hstable : ∀ k, 0<k → k≤n →
      Nat.card {q : OrderedShape V // shapeWeight q=k}=Nat.card (FullIrredClass (k-1))) :
    (Nat.card (RootDecoration V n):ℚ) =
      ((brownSeries 1) * actualI.subst (X*(brownSeries 1)^2)).coeff n := by
  letI : Fintype (OrderedShape V) := Fintype.ofFinite _
  letI : Fintype (RootedDiskClass V 0) := Fintype.ofFinite _
  letI (k : ℕ) : Fintype {q : OrderedShape V // shapeWeight q=k} := Fintype.ofFinite _
  letI (q : OrderedShape V) (k : ℕ) : Fintype (RootDecorationAtWeight V q k) := Fintype.ofFinite _
  rw [Nat.card_congr (rootDecoration_split V n),Nat.card_eq_fintype_card,Fintype.card_sigma,Nat.cast_sum,
    coeff_root_substitution,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro k _
  rw [Fintype.card_sigma,Nat.cast_sum]
  by_cases hk : k.val=0
  · haveI : IsEmpty {q : OrderedShape V // shapeWeight q=k.val} :=
      ⟨fun q => by have h := shapeWeight_positive q.val; have := q.property; omega⟩
    simp [hk,actualI]
  · have hkp : 0<k.val := by omega
    have hkn : k.val≤n := by omega
    have hcount (q : {q : OrderedShape V // shapeWeight q=k.val}) :
        (Nat.card (RootDecorationAtWeight V q.val (n-k.val)):ℚ) =
          ((brownSeries 1)^(2*k.val+1)).coeff (n-k.val) := by
      rw [rootDecorationAtWeight_count V q.val _ (by omega),q.property]
    rw [actualI,PowerSeries.coeff_mk,ite_eq_right hk]
    simp only [← Nat.card_eq_fintype_card]
    calc
      _ = ∑ _q : {q : OrderedShape V // shapeWeight q=k.val},
          ((brownSeries 1)^(2*k.val+1)).coeff (n-k.val) := sum_congr rfl fun q _ => hcount q
      _ = (Nat.card {q : OrderedShape V // shapeWeight q=k.val}:ℚ) *
          ((brownSeries 1)^(2*k.val+1)).coeff (n-k.val) := by simp [sum_const,nsmul_eq_mul,Nat.card_eq_fintype_card]
      _ = _ := by rw [hstable k.val hkp hkn]

/-- Unconditional exact finite root-count composition, with the actual
cross-ambient irreducible-class stabilization theorem. -/
theorem rootDecoration_count_stable (n : ℕ) (hsize : n+5≤Nat.card V) :
    (Nat.card (RootDecoration V n):ℚ) =
      ((brownSeries 1) * actualI.subst (X*(brownSeries 1)^2)).coeff n :=
  rootDecoration_count V n hsize fun k hk hkn =>
    IrredAmbientStability.stable_count k hk (by omega)

end RandomThresholds.PlanarEnumeration
