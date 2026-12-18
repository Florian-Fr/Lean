module

public import TopComb.Cohomology.Grassmann.BundleInjectiveBasic
public import TopComb.Cohomology.Grassmann.BundleInjectiveExact

@[expose] public section

/-!
# Mayer–Vietoris exactness for the source of the Leray–Hirsch map

Take finite direct sums of the Mayer–Vietoris sequences, one for each fibre
degree. The component in base degree zero has no incoming boundary.
-/

noncomputable section
open CategoryTheory Set
open scoped DirectSum
open TopComb.Height
open TopComb.Postnikov (pull pull_comp pull_id)
namespace TopComb.Geometry.Bundle

variable {B B' E E' : Type} [TopologicalSpace B] [TopologicalSpace B']
  [TopologicalSpace E] [TopologicalSpace E'] {d n : ℕ}

private theorem J_ext {i j : J d n} (h : i.1.1.1 = j.1.1.1) : i = j := by
  obtain ⟨⟨⟨p,q⟩, hp⟩, ⟨⟨⟩, hi⟩⟩ := i
  obtain ⟨⟨⟨s,t⟩, hs⟩, ⟨⟨⟩, hj⟩⟩ := j
  change p = s at h
  change p + q = n at hp
  change s + t = n at hs
  subst s
  obtain rfl : q = t := by omega
  rfl

private theorem source_exists (g : ∀ i : J d n, H B i.1.1.2) :
    ∃ a : Source B d n, ∀ i, a i = g i := by
  have : Finite (J d n) := Finite.of_injective
    (fun i : J d n => (⟨i.1.1.1, Nat.lt_succ_of_le i.2.2⟩ : Fin (d+1)))
      (fun _ _ h => J_ext (congrArg Fin.val h))
  let := Fintype.ofFinite (J d n)
  obtain ⟨a, ha⟩ := (DirectSum.linearEquivFunOnFintype F (J d n)
    (fun i => graded B i.1.1.2)).surjective g
  exact ⟨a, fun i => congrFun ha i⟩

theorem source_induction {motive : Source B d n → Prop} (x : Source B d n)
    (zero : motive 0) (add : ∀ x y, motive x → motive y → motive (x+y))
    (of_single : ∀ p q (h : p+q=n) (i : Index d p) a, motive (single h i a)) :
    motive x := by
  induction x using DirectSum.induction_on with
  | zero => exact zero
  | add a b ha hb => exact add a b ha hb
  | of i a =>
    obtain ⟨⟨⟨p,q⟩, h⟩, j⟩ := i
    exact of_single p q h j a

/-- Componentwise pullback. -/
def res (g : C(B',B)) (d n : ℕ) : Source B d n →ₗ[F] Source B' d n :=
  DirectSum.lmap (fun j : J d n => (pull g R j.1.1.2).hom)

theorem res_apply (g : C(B',B)) (x : Source B d n) (i : J d n) :
    res g d n x i = pull g R i.1.1.2 (x i) :=
  DirectSum.lmap_apply _ _ _

theorem res_single (g : C(B',B)) {p q : ℕ} (h : p+q=n) (i : Index d p) (a : H B q) :
    res g d n (single h i a) = single h i (pull g R q a) :=
  DirectSum.lmap_lof _ _ _

theorem pull_lh (f : C(E,B)) (f' : C(E',B')) (g : C(B',B)) (k : C(E',E))
    (hfg : f.comp k = g.comp f') (w : H E 1) (x : Source B d n) :
    pull k R n (lh f d w n x) = lh f' d (pull k R 1 w) n (res g d n x) := by
  induction x using source_induction with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | of_single p q h i a =>
    rw [lh_single, pull_cup, ← pull_comp, hfg, pull_comp, pull_mono, res_single, lh_single]

variable {U V : Set B} (hU : IsOpen U) (hV : IsOpen V) (hc : U ∪ V = univ)

def shift (i : J d n) : J d (n+1) :=
  ⟨⟨(i.1.1.1,i.1.1.2+1), by
    change i.1.1.1 + (i.1.1.2+1) = n+1
    rw [← add_assoc, i.1.2]⟩, i.2⟩

/-- The connecting map in each fixed fibre degree. -/
def deltaS (d n : ℕ) : Source ↥(U ∩ V) d n →ₗ[F] Source B d (n+1) :=
  DirectSum.toModule F _ _ fun i =>
    (DirectSum.lof F _ (fun j : J d (n+1) => graded B j.1.1.2) (shift i)) ∘ₗ
      (delta hU hV hc i.1.1.2).hom

theorem deltaS_single {p q : ℕ} (h : p+q=n) (i : Index d p) (a : H ↥(U ∩ V) q) :
    deltaS hU hV hc d n (single h i a) =
      single (show p + (q+1) = n+1 by omega) i (delta hU hV hc q a) := by
  simp [deltaS, single, shift]
  rfl

theorem single_self {p q : ℕ} (h : p+q=n) (i : Index d p) (a : H B q) :
    single h i a ⟨⟨(p,q), h⟩, i⟩ = a :=
  DirectSum.of_eq_same _ _

private theorem deltaS_shift (x : Source ↥(U ∩ V) d n) (j : J d n) :
    deltaS hU hV hc d n x (shift j) = delta hU hV hc j.1.1.2 (x j) := by
  induction x using source_induction with
  | zero => rw [map_zero, DFinsupp.zero_apply, DFinsupp.zero_apply, map_zero]; rfl
  | add a b ha hb =>
    rw [map_add, DFinsupp.add_apply, ha, hb, DFinsupp.add_apply, map_add]
    rfl
  | of_single p q h i a =>
    rw [deltaS_single]
    by_cases hj : j = ⟨⟨(p,q),h⟩,i⟩
    · subst j
      rw [single_self]
      exact single_self _ _ _
    · have h₁ : single h i a j = 0 := DirectSum.of_eq_of_ne _ _ _ hj
      rw [h₁, map_zero]
      exact DirectSum.of_eq_of_ne _ _ _ (fun he => hj (J_ext
        (congrArg (fun k : J d (n+1) => k.1.1.1) he)))

private theorem deltaS_base_zero (x : Source ↥(U ∩ V) d n) (j : J d (n+1))
    (hj : j.1.1.2 = 0) : deltaS hU hV hc d n x j = 0 := by
  induction x using source_induction with
  | zero => rw [map_zero, DFinsupp.zero_apply]
  | add a b ha hb => rw [map_add, DFinsupp.add_apply, ha, hb, zero_add]
  | of_single p q h i a =>
    rw [deltaS_single]
    refine DirectSum.of_eq_of_ne _ _ _ fun he => ?_
    have hq : j.1.1.2 = q+1 := congrArg (fun k : J d (n+1) => k.1.1.2) he
    omega


include hU hV hc in
theorem extendS (a : Source U d n) (b : Source V d n)
    (hab : res (ContinuousMap.inclusion inter_subset_left) d n a =
      res (ContinuousMap.inclusion inter_subset_right) d n b) :
    ∃ x : Source B d n, res (ContinuousMap.subtypeVal U) d n x = a ∧
      res (ContinuousMap.subtypeVal V) d n x = b := by
  have hex (i : J d n) := extend hU hV hc (a i) (b i) (by
    rw [← res_apply, hab, res_apply])
  choose g hg hg' using hex
  obtain ⟨x, hx⟩ := source_exists g
  exact ⟨x, DirectSum.ext fun i => by rw [res_apply, hx]; exact hg i,
    DirectSum.ext fun i => by rw [res_apply, hx]; exact hg' i⟩

theorem of_deltaS_zero (x : Source ↥(U ∩ V) d n) (hx : deltaS hU hV hc d n x = 0) :
    ∃ a : Source U d n, ∃ b : Source V d n, res (ContinuousMap.inclusion inter_subset_left) d n a -
      res (ContinuousMap.inclusion inter_subset_right) d n b = x := by
  have hex (i : J d n) := of_delta_zero hU hV hc (x i) (by
    rw [← deltaS_shift, hx, DFinsupp.zero_apply]; rfl)
  choose g k hg using hex
  obtain ⟨a, ha⟩ := source_exists g
  obtain ⟨b, hb⟩ := source_exists k
  refine ⟨a, b, DirectSum.ext fun i => ?_⟩
  rw [DFinsupp.sub_apply, res_apply, res_apply, ha, hb]
  exact hg i

theorem deltaS_sub (a : Source U d n) (b : Source V d n) :
    deltaS hU hV hc d n (res (ContinuousMap.inclusion inter_subset_left) d n a -
      res (ContinuousMap.inclusion inter_subset_right) d n b) = 0 := by
  apply DirectSum.ext
  rintro ⟨⟨⟨p, _ | q⟩, h⟩, i⟩
  · exact deltaS_base_zero hU hV hc _ _ rfl
  · change p + (q+1) = n+1 at h
    let j : J d n := ⟨⟨(p,q),by change p+q=n; omega⟩, i⟩
    refine (deltaS_shift hU hV hc _ j).trans ?_
    rw [DFinsupp.sub_apply, res_apply, res_apply]
    exact delta_sub hU hV hc _ _

theorem exists_deltaS (x : Source B d (n+1))
    (ha : res (ContinuousMap.subtypeVal U) d (n+1) x = 0)
    (hb : res (ContinuousMap.subtypeVal V) d (n+1) x = 0) :
    ∃ y, deltaS hU hV hc d n y = x := by
  have hex (i : J d n) := exists_delta hU hV hc (n := i.1.1.2) (x (shift i))
    (by exact (res_apply _ x (shift i)).symm.trans (by rw [ha]; rfl))
    (by exact (res_apply _ x (shift i)).symm.trans (by rw [hb]; rfl))
  choose g hg using hex
  obtain ⟨y, hy⟩ := source_exists g
  refine ⟨y, DirectSum.ext ?_⟩
  rintro ⟨⟨⟨p, _ | q⟩, h⟩, i⟩
  · let j : J d (n+1) := ⟨⟨(p,0),h⟩, i⟩
    refine (deltaS_base_zero hU hV hc y j rfl).trans
      (zero_of_restrict_zero hU hV hc (x j) ?_ ?_).symm
    · exact (res_apply _ x j).symm.trans (by rw [ha]; rfl)
    · exact (res_apply _ x j).symm.trans (by rw [hb]; rfl)
  · change p + (q+1) = n+1 at h
    let j : J d n := ⟨⟨(p,q),by change p+q=n; omega⟩, i⟩
    refine (deltaS_shift hU hV hc y j).trans ?_
    rw [hy]
    exact hg j

include hU hV hc in
theorem zero_of_res_zero (x : Source B d 0)
    (ha : res (ContinuousMap.subtypeVal U) d 0 x = 0)
    (hb : res (ContinuousMap.subtypeVal V) d 0 x = 0) : x = 0 := by
  apply DirectSum.ext
  rintro ⟨⟨⟨p,q⟩, h⟩, i⟩
  change p + q = 0 at h
  obtain rfl : q = 0 := by omega
  let j : J d 0 := ⟨⟨(p,0),h⟩,i⟩
  exact zero_of_restrict_zero hU hV hc (x j)
    ((res_apply _ x j).symm.trans (by rw [ha]; rfl))
    ((res_apply _ x j).symm.trans (by rw [hb]; rfl))

end TopComb.Geometry.Bundle
