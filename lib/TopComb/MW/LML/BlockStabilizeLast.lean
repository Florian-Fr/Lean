module

public import TopComb.MW.LML.BlockFacetRestriction

@[expose] public section

/-! # Composition and stabilization of extendible rim maps

All restrictions in this file are pointwise on the full closed rim. In
particular a change of coordinates may move the base away from its zero section.
-/

noncomputable section

namespace TopComb.MW.LinearFrame.LML

open Set Metric TauCeti
local notation "V" => fun n : ℕ => Fin n → ℝ
local notation "R" => diskRim
variable {k m : ℕ} {a b : PLEquiv (R k m) (R k m)}

abbrev rimInProduct (u : R k m) : Cube (k+1) ×ˢ Cube m :=
  ⟨u.val,diskRim_subset u.2⟩

/-- Composition of the two ambient extensions realizes the composite on the rim. -/
theorem RimExtends.trans (ha : RimExtends a) (hb : RimExtends b) : RimExtends (a.trans b) := by
  obtain ⟨A,hA⟩ := ha
  obtain ⟨B,hB⟩ := hb
  refine ⟨A.trans B,fun x => ?_⟩
  have hx : A.toHomeomorph (rimInProduct x) = rimInProduct (a.toHomeomorph x) := Subtype.ext (hA x)
  change (B.toHomeomorph (A.toHomeomorph (rimInProduct x)) : V (k+1) × V m) = _
  rw [hx]
  exact hB _

/-- Inverses of exact restrictions are exact restrictions of the inverses. -/
theorem RimExtends.symm (h : RimExtends a) : RimExtends a.symm := by
  obtain ⟨A,hA⟩ := h
  refine ⟨A.symm,fun x => ?_⟩
  apply congrArg Subtype.val (show A.toHomeomorph.symm (rimInProduct x) =
    rimInProduct (a.toHomeomorph.symm x) from ?_)
  apply A.toHomeomorph.injective
  rw [Homeomorph.apply_symm_apply]
  apply Subtype.ext
  exact (congrArg Subtype.val (a.toHomeomorph.apply_symm_apply x)).symm.trans (hA _).symm

/-- An extension depends only on the values of the given rim map. -/
theorem RimExtends.congr (h : RimExtends a) (ab : ∀ x, a.toHomeomorph x = b.toHomeomorph x) :
    RimExtends b := by
  obtain ⟨A,hA⟩ := h
  exact ⟨A,fun x => (hA x).trans (congrArg Subtype.val (ab x))⟩

/-- Drop the last normal coordinate of a point of the rim. -/
abbrev rimInit (x : R k (m+1)) : R k m :=
  ⟨(x.val.1,Fin.init x.val.2),x.2.1,((mem_cube_split_last _).1 x.2.2).1⟩

theorem stabilizeLast_apply (f : PLEquiv (R k m) (R k m)) (x : R k (m+1)) :
    ((stabilizeLast f).toHomeomorph x : V (k+1) × V (m+1)) =
      ((f.toHomeomorph (rimInit x)).val.1,Fin.snoc (f.toHomeomorph (rimInit x)).val.2 (x.val.2 (Fin.last m))) :=
  (exists_stabilize_last f).choose_spec x

theorem rimInit_stabilizeLast (f : PLEquiv (R k m) (R k m)) (x : R k (m+1)) :
    rimInit ((stabilizeLast f).toHomeomorph x) = f.toHomeomorph (rimInit x) := by
  apply Subtype.ext
  change (((stabilizeLast f).toHomeomorph x).val.1,Fin.init ((stabilizeLast f).toHomeomorph x).val.2) = _
  rw [stabilizeLast_apply,Fin.init_snoc]

theorem last_stabilizeLast (f : PLEquiv (R k m) (R k m)) (x : R k (m+1)) :
    ((stabilizeLast f).toHomeomorph x).val.2 (Fin.last m) = x.val.2 (Fin.last m) := by
  simp only [stabilizeLast_apply,Fin.snoc_last]

/-- Adding a spare normal coordinate to an exact extension adds the identity on that
coordinate over both the core disk and its rim. -/
theorem RimExtends.stabilizeLast (ha : RimExtends a) : RimExtends (LML.stabilizeLast a) := by
  obtain ⟨A,hA⟩ := ha
  obtain ⟨P,hP⟩ := exists_product_map A (PLEquiv.refl (Icc (-1 : ℝ) 1))
  let s := splitBaseLast k m (Cube (k+1))
  refine ⟨(s.trans P).trans s.symm,fun x => ?_⟩
  let t := s.toHomeomorph (rimInProduct x)
  let join := fun z : (V (k+1) × V m) × ℝ => (z.1.1,(Fin.snoc z.1.2 z.2 : V (m+1)))
  have h := congrArg join (hP t)
  change join (P.toHomeomorph t) = _
  rw [h,stabilizeLast_apply]
  change ((A.toHomeomorph (rimInProduct (rimInit x))).val.1,
    (Fin.snoc (A.toHomeomorph (rimInProduct (rimInit x))).val.2 (x.val.2 (Fin.last m)) : V (m+1))) = _
  rw [hA]

/-- Adding the identity in all of a given number of trailing coordinates. -/
def stabilizeMany (a : PLEquiv (R k m) (R k m)) (r : ℕ) : PLEquiv (R k (m+r)) (R k (m+r)) :=
  match r with
  | 0 => a
  | r+1 => stabilizeLast (stabilizeMany a r)

/-- Iteration uses an inverse at each intermediate rank, since the correction
acts before the transition. The final map fixes the datum on its whole rim. -/
theorem exists_iterated_correction_from {s j : ℕ} (hr : k+2 ≤ j)
    (first : BlockRim k s → PLEquiv (R k j) (R k j))
    (base : ∀ δ : BlockRim k j, ∃ a : BlockRim k s, RimExtends ((first a).trans δ.val))
    (one : ∀ (n : ℕ), k+2 ≤ n → ∀ δ : BlockRim k (n+1),
      ∃ a : BlockRim k n, RimExtends ((stabilizeLast a.val).trans δ.val))
    (r : ℕ) (δ : BlockRim k (j+r)) :
    ∃ a : BlockRim k s, RimExtends ((stabilizeMany (first a) r).trans δ.val) := by
  induction r with
  | zero =>
    exact base δ
  | succ r ih =>
    obtain ⟨b,hb⟩ := one (j+r) (by omega) δ
    let c : BlockRim k (j+r) := ⟨b.val.symm,b.property.symm⟩
    obtain ⟨a,ha⟩ := ih c
    refine ⟨a,(ha.stabilizeLast.trans hb).congr fun x => ?_⟩
    apply δ.val.toHomeomorph.injective.eq_iff.mpr
    apply Subtype.ext
    let f := stabilizeMany (first a) r
    change ((stabilizeLast b.val).toHomeomorph ((stabilizeLast (f.trans c.val)).toHomeomorph x)).val =
      ((stabilizeLast f).toHomeomorph x).val
    rw [stabilizeLast_apply,rimInit_stabilizeLast,last_stabilizeLast,stabilizeLast_apply]
    change ((b.val.toHomeomorph (b.val.toHomeomorph.symm (f.toHomeomorph (rimInit x)))).val.1,
        (Fin.snoc (b.val.toHomeomorph (b.val.toHomeomorph.symm (f.toHomeomorph (rimInit x)))).val.2
          (x.val.2 (Fin.last (j+r))) : V (j+r+1))) = _
    rw [Homeomorph.apply_symm_apply]

/-- First add the longitudinal coordinate, then all the vertical coordinates. -/
theorem exists_iterated_block_correction {s : ℕ} (hr : k+2 ≤ s)
    (one : ∀ (n : ℕ), k+2 ≤ n → ∀ δ : BlockRim k (n+1),
      ∃ a : BlockRim k n, RimExtends ((stabilizeLast a.val).trans δ.val))
    (r : ℕ) (δ : BlockRim k (s+1+r)) :
    ∃ a : BlockRim k s, RimExtends ((stabilizeMany (stabilizeLast a.val) r).trans δ.val) :=
  exists_iterated_correction_from (by omega : k+2 ≤ s+1) (fun a => stabilizeLast a.val) (one s hr) one r δ

/-- Correction in a chosen block of s coordinates with r spare coordinates. -/
theorem exists_initial_block_correction {s : ℕ} (hr : k+2 ≤ s)
    (one : ∀ (n : ℕ), k+2 ≤ n → ∀ δ : BlockRim k (n+1),
      ∃ a : BlockRim k n, RimExtends ((stabilizeLast a.val).trans δ.val))
    (r : ℕ) (δ : BlockRim k (s+r)) :
    ∃ a : BlockRim k s, RimExtends ((stabilizeMany a.val r).trans δ.val) := by
  refine exists_iterated_correction_from hr Subtype.val (fun d => ?_) one r δ
  refine ⟨⟨d.val.symm,d.property.symm⟩,PLEquiv.refl _,fun x => ?_⟩
  exact (congrArg Subtype.val (d.val.toHomeomorph.apply_symm_apply x)).symm

end TopComb.MW.LinearFrame.LML
