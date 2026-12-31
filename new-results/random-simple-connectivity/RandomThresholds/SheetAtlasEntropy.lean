import RandomThresholds.ExactLabelEntropy
import RandomThresholds.ActualMarkedEntropy
import RandomThresholds.ActualOrdinaryEntropy
import RandomThresholds.PlanarEnumerationSheetCatalogue
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open Finset
open scoped Classical
namespace RandomThresholds
open PlanarEnumeration Pruning

/-- A true marked sphere with at most b erased original triangle slots. -/
abbrev TriangleErasures (q b : ℕ) :=
  {T : Finset {f : Finset (Fin q) // f.card=3} // T.card≤b}

theorem triangleErasures_bound (q b Q : ℕ) (hq : q≤Q) :
    (Nat.card (TriangleErasures q b):ℝ) ≤ ((Q:ℝ)+2)^(3*b) := by
  have hc := ActualOrdinaryEntropy.ordinary_mark_choices (V:=Fin q) b
  simp only [Nat.card_fin] at hc
  have hchoose : (q.choose 3:ℝ)≤(Q:ℝ)^3 := by
    exact_mod_cast (Nat.choose_le_pow q 3).trans (Nat.pow_le_pow_left hq 3)
  calc
    _ ≤ ((q.choose 3+1:ℕ):ℝ)^b := hc
    _ ≤ (((Q:ℝ)+2)^3)^b := by
      apply pow_le_pow_left₀ (by positivity)
      push_cast
      nlinarith [sq_nonneg (Q:ℝ),Nat.cast_nonneg (α:=ℝ) Q]
    _ = _ := by rw [← pow_mul]

theorem two_mul_add_one_le_pow_three (j : ℕ) : 2*j+1≤3^j := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ]; omega

/-- Uniform polynomial mark bound for actual irreducibly marked chart
catalogues, with leading base ν = reciprocal of the chosen subcritical
Fusy value and polynomial overhead only per mark. -/
theorem actualMarkedClass_uniform_bound {t ν : ℝ} (ht : 0<t) (ht' : t<1/2)
    (hν : ν=(fuseZ t)⁻¹) (hν1 : 1≤ν) (q J Q : ℕ) (hq : q≤Q) :
    (Nat.card (MarkedClass (Fin q) J):ℝ) ≤ ν^q*(100*((Q:ℝ)+2)^18)^J := by
  letI : Fintype (OrderedShape (Fin q)) := Fintype.ofFinite _
  have hc := ActualMarkedEntropy.actual_marked_triangle_bound (V:=Fin q) ht ht' J
  simp only [Nat.card_fin,Fintype.card_fin] at hc
  have hchoose : (q.choose 3:ℝ)≤(Q:ℝ)^3 := by
    exact_mod_cast (Nat.choose_le_pow q 3).trans (Nat.pow_le_pow_left hq 3)
  have hz : 0<fuseZ t := by unfold fuseZ; positivity
  have hbase : (q.choose 3:ℝ)+2≤((Q:ℝ)+2)^3 := by
    nlinarith [sq_nonneg (Q:ℝ),Nat.cast_nonneg (α:=ℝ) Q]
  have hpoly : ((2*J+1:ℕ):ℝ)≤3^J := by
    exact_mod_cast two_mul_add_one_le_pow_three J
  have h1 : (64/27:ℝ)^(2*J)*2^(2*J)≤(25:ℝ)^J := by
    rw [← mul_pow,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  calc
    _ ≤ ((2*J+1:ℕ):ℝ) * ((64/27)^(2*J) / (fuseZ t)^(q-3) *
        2^(2*J) * (((q.choose 3:ℕ):ℝ)+2)^(6*J)) := hc
    _ = ((2*J+1:ℕ):ℝ) * ν^(q-3) * ((64/27)^(2*J)*2^(2*J)) *
        (((q.choose 3:ℕ):ℝ)+2)^(6*J) := by rw [hν,inv_pow,div_eq_mul_inv]; ring
    _ ≤ (3:ℝ)^J * ν^q * (25:ℝ)^J * (((Q:ℝ)+2)^3)^(6*J) := by
      gcongr
      exact Nat.sub_le _ _
    _ ≤ ν^q*(100*((Q:ℝ)+2)^18)^J := by
      rw [← pow_mul,show 3*(6*J)=18*J by omega,pow_mul]
      calc
        _ = ν^q*(75*((Q:ℝ)+2)^18)^J := by rw [mul_pow]; rw [show (75:ℝ) = 3*25 by norm_num,mul_pow]; ring
        _ ≤ _ := by gcongr; norm_num

/-- Rooted sphere catalogue classes genuinely form a finite type, also
in the vacuous cases of fewer than three available labels. -/
theorem finiteRootedSphereClass (q : ℕ) : Finite (RootedSphereClass (Fin q)) := by
  let f (A : OrderedSphere (Fin q)) :
      Set (Finset (Fin q)) × BoundedRecord (Fin q) 3 :=
    (↑A.rooted.sphere,⟨A.order,A.order_length.le⟩)
  have hinj : Function.Injective f := by
    intro A B h
    have hs : A.rooted.sphere=B.rooted.sphere := SetLike.coe_injective (congrArg Prod.fst h)
    have ho : A.order=B.order := congrArg (fun x => x.2.val) h
    have hr : A.rooted.root=B.rooted.root := A.order_set.symm.trans ((congrArg List.toFinset ho).trans B.order_set)
    cases A with
    | mk RA oa ola osa fa =>
      cases B with
      | mk RB ob olb osb fb =>
        cases RA
        cases RB
        cases hs
        cases hr
        cases ho
        rfl
  letI : Finite (OrderedSphere (Fin q)) := Finite.of_injective f hinj
  exact Finite.of_surjective (Quotient.mk _) Quotient.mk_surjective

/-- Actual flattened chart role slots, plus a bounded number of additional
roles used by separately retained lost original triangles. -/
abbrev AtlasRole (m extra : ℕ) (q : Fin m→ℕ) := (Σ i : Fin m, Fin (q i)) ⊕ Fin extra

theorem atlasRole_card (m extra : ℕ) (q : Fin m→ℕ) :
    Fintype.card (AtlasRole m extra q)=(∑ i,q i)+extra := by
  rw [Fintype.card_sum,Fintype.card_sigma]
  simp

def atlasRoleIndex (m extra : ℕ) (q : Fin m→ℕ) :
    AtlasRole m extra q ≃ Fin ((∑ i,q i)+extra) :=
  (Fintype.equivFin _).trans (finCongr (atlasRole_card m extra q))

abbrev MarkedSheetAtlas (m extra W n R : ℕ) (q J b : Fin m→ℕ) :=
  (∀ i,MarkedClass (Fin (q i)) (J i) × TriangleErasures (q i) (b i)) ×
    ExactLabeling ((∑ i,q i)+extra) W n ×
      TriangleErasures ((∑ i,q i)+extra) R

/-- Actual reconstructed original triangles from marked sphere atlas,
erasure slots, and separately retained lost triangles. -/
def markedAtlasTriangles {m extra W n R : ℕ} {q J b : Fin m→ℕ}
    (A : MarkedSheetAtlas m extra W n R q J b) : Finset (Finset (Fin n)) :=
  (univ.biUnion fun i : Fin m =>
    (chartTriangles (A.1 i).1 \ ((A.1 i).2.val.image Subtype.val)).image
      (fun f => f.image (fun v => A.2.1.val (atlasRoleIndex m extra q (.inl ⟨i,v⟩))))) ∪
  (A.2.2.val.image (fun f => f.val.image A.2.1.val))

/-- The product entropy of actual marked sphere atlas data at fixed sheet
sizes and mark/erasure allocations. All extra roles only affect the
polynomial repeated-label overhead and the explicit number W of genuine
original labels. -/
theorem markedSheetAtlas_count {t ν : ℝ} (ht : 0<t) (ht' : t<1/2)
    (hν : ν=(fuseZ t)⁻¹) (hν1 : 1≤ν)
    (m extra W n R : ℕ) (q J b : Fin m→ℕ) :
    let Q := (∑ i,q i)+extra
    (Nat.card (MarkedSheetAtlas m extra W n R q J b):ℝ) ≤
      (n:ℝ)^W*((Q:ℝ)^2+1)^(Q-W)*ν^Q*
        (100*((Q:ℝ)+2)^18)^(∑ i,J i)*((Q:ℝ)+2)^(3*((∑ i,b i)+R)) := by
  dsimp only
  let Q := (∑ i,q i)+extra
  let A := fun i : Fin m => MarkedClass (Fin (q i)) (J i) × TriangleErasures (q i) (b i)
  letI (i : Fin m) : Finite (RootedSphereClass (Fin (q i))) := finiteRootedSphereClass _
  letI (i : Fin m) : Fintype (A i) := Fintype.ofFinite _
  have hq (i : Fin m) : q i≤Q := by
    have h := single_le_sum (f:=q) (fun _ _ => Nat.zero_le _) (mem_univ i)
    dsimp [Q]; omega
  have hlocal (i : Fin m) : (Fintype.card (A i):ℝ) ≤
      ν^(q i)*(100*((Q:ℝ)+2)^18)^(J i)*((Q:ℝ)+2)^(3*b i) := by
    rw [← Nat.card_eq_fintype_card]
    change (Nat.card (MarkedClass (Fin (q i)) (J i) × TriangleErasures (q i) (b i)):ℝ)≤_
    rw [Nat.card_prod,Nat.cast_mul]
    exact mul_le_mul (actualMarkedClass_uniform_bound ht ht' hν hν1 _ _ _ (hq i))
      (triangleErasures_bound _ _ _ (hq i)) (Nat.cast_nonneg _) (by positivity)
  have hProd : (Nat.card (∀ i,A i):ℝ) ≤
      ν^Q*(100*((Q:ℝ)+2)^18)^(∑ i,J i)*((Q:ℝ)+2)^(3*(∑ i,b i)) := by
    rw [Nat.card_eq_fintype_card,Fintype.card_pi,Nat.cast_prod]
    calc
      _ ≤ ∏ i : Fin m,ν^(q i)*(100*((Q:ℝ)+2)^18)^(J i)*((Q:ℝ)+2)^(3*b i) :=
        prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => hlocal i)
      _ = ν^(∑ i,q i)*(100*((Q:ℝ)+2)^18)^(∑ i,J i)*((Q:ℝ)+2)^(3*(∑ i,b i)) := by
        rw [prod_mul_distrib,prod_mul_distrib,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,
          prod_pow_eq_pow_sum,← Finset.mul_sum]
      _ ≤ _ := by gcongr; exact Nat.le_add_right _ _
  have hlabel : ((Nat.card (ExactLabeling Q W n)):ℝ)≤(n:ℝ)^W*((Q:ℝ)^2+1)^(Q-W) := by
    have H := exactLabeling_card_bound Q W n
    rw [← Nat.card_eq_fintype_card] at H
    rw [pow_two]
    exact_mod_cast H
  change (Nat.card ((∀ i,A i) × ExactLabeling Q W n × TriangleErasures Q R):ℝ)≤_
  rw [Nat.card_prod,Nat.card_prod,Nat.cast_mul,Nat.cast_mul]
  calc
    _ ≤ (ν^Q*(100*((Q:ℝ)+2)^18)^(∑ i,J i)*((Q:ℝ)+2)^(3*(∑ i,b i)))*
      ((n:ℝ)^W*((Q:ℝ)^2+1)^(Q-W)*((Q:ℝ)+2)^(3*R)) := by
        gcongr
        exact triangleErasures_bound _ _ _ le_rfl
    _ = _ := by
      rw [Nat.mul_add,pow_add]
      ring

end RandomThresholds
