module

public import TopComb.LadderGroup.Triples

/-!
# From unified generators to right-angled Artin relations

The two maps from the conjugation formulas are inverse on the presented
groups. For widths at least n the anchor is zero, so one choice in (15)
supplies each required commutator independently of the height-two bounds.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace TopComb.LadderGroup

open SquareBraids

variable {p n a b c : ℕ}

/-- For a wide board all anchors have exponent zero. -/
theorem wide_raw {A : Type*} [Group A] {g : ℕ → A} (hp : n ≤ p)
    (he : Reduced p n g) : Raw (n-p) (n-1) g := by
  intro i j hi hij hj
  have ha : Admissible p n (n-1-j) 0 i (j-i-1) 0 := by
    dsimp only [Admissible]
    omega
  have h := he _ _ _ _ _ ha
  rw [show 0+i+(j-i-1)+1 = j by omega] at h
  apply (at_anchor hi hij).mp
  rw [show anchor (n-p) i j = 0 by unfold anchor; split <;> omega]
  exact (at_factor _).mpr h

theorem expansion (hn : 2 ≤ n) (hw : n ≤ p ∨ n+3 ≤ 2*p)
    (ha : Allowed p n a b c) :
    eps p n a b = expand p n (base p n (eps p n)) a b := by
  by_cases h : n+3 ≤ 2*p
  · exact generation (eps_unified p n) h ha
  have he : n = 2 ∧ p = 2 ∧ a = 0 ∧ b = 1 := by unfold Allowed at ha; omega
  obtain ⟨rfl,rfl,rfl,rfl⟩ := he
  simp [expand,base,move,offset]

theorem allowed_base (hw : n ≤ p ∨ n+3 ≤ 2*p)
    (hb : 1 ≤ b) (hb' : b ≤ n-1) :
    Allowed p n (n-p-b/2) b (n-1-(n-p-b/2)-b) := by
  unfold Allowed
  omega

/-- The preferred family satisfies (27) for both width ranges of Theorem 1.5. -/
theorem preferred_raw (hn : 2 ≤ n) (hw : n ≤ p ∨ n+5 ≤ 2*p) :
    Raw (n-p) (n-1) (base p n (eps p n)) := by
  by_cases hp : n ≤ p
  · apply wide_raw hp
    apply expanded_iff.mp
    exact unified_congr (eps_unified p n) fun _ _ _ ha => expansion hn (Or.inl hp) ha
  have hb : n+5 ≤ 2*p := hw.resolve_left hp
  exact (reduced_iff (by omega) hb).mp (unified_reduced (by omega) hb (eps_unified p n))

/-- Collapse of each column to a single generator and its conjugates. -/
def collapse (p n : ℕ) : Ladder p n →* Gens (n-p) (n-1) :=
  evaluate (expanded_iff.mpr left_raw.reduced)

/-- The inclusion of the preferred family into the unified group. -/
def includeBase (hn : 2 ≤ n) (hw : n ≤ p ∨ n+5 ≤ 2*p) :
    Gens (n-p) (n-1) →* Ladder p n :=
  PresentedGroup.toGroup (f := preferred p n)
    ((raw_words_iff _ (g := base p n (eps p n)) (fun _ => lift_letter _)).mpr
      (preferred_raw hn hw))

theorem collapse_eps (ha : Allowed p n a b c) :
    collapse p n (eps p n a b) = expand p n (left (n-p) (n-1)) a b :=
  evaluate_apply _ ha

theorem includeBase_apply (hn : 2 ≤ n) (hw : n ≤ p ∨ n+5 ≤ 2*p) (i : ℕ)
    (hi : 1 ≤ i) (hi' : i ≤ n-1) :
    includeBase hn hw (left (n-p) (n-1) i) = base p n (eps p n) i := by
  rw [left,letter,dite_eq_left (And.intro hi hi')]
  exact PresentedGroup.toGroup.of _

theorem collapse_include (hn : 2 ≤ n) (hw : n ≤ p ∨ n+5 ≤ 2*p) :
    (collapse p n).comp (includeBase hn hw) = MonoidHom.id _ := by
  apply PresentedGroup.ext
  intro i
  have h := allowed_base (show n ≤ p ∨ n+3 ≤ 2*p by omega) i.property.1 i.property.2
  have he : left (n-p) (n-1) i.val = PresentedGroup.of i := by rw [left,letter_apply]; rfl
  rw [MonoidHom.comp_apply,MonoidHom.id_apply,← he,includeBase_apply hn hw _ i.property.1
    i.property.2,base,collapse_eps h]
  exact congrFun (base_expand p n _) i.val

theorem include_collapse (hn : 2 ≤ n) (hw : n ≤ p ∨ n+5 ≤ 2*p) :
    (includeBase hn hw).comp (collapse p n) = MonoidHom.id _ := by
  apply PresentedGroup.ext
  intro z
  obtain ⟨c,h⟩ := z.property
  have hb : 1 ≤ z.val.2 ∧ z.val.2 ≤ n-1 := by unfold Allowed at h; omega
  rw [MonoidHom.comp_apply,MonoidHom.id_apply,← eps_val,collapse_eps h,
    expansion hn (by omega) h,expand,expand,move,move,map_mul,map_mul,map_inv,map_zpow,
    includeBase_apply hn hw _ (by omega : 1 ≤ n-1) le_rfl,includeBase_apply hn hw _ hb.1 hb.2]

/-- The Tietze reduction from (16) to (27). -/
def toReduced (hn : 2 ≤ n) (hw : n ≤ p ∨ n+5 ≤ 2*p) :
    Ladder p n ≃* Gens (n-p) (n-1) :=
  (collapse p n).toMulEquiv (includeBase hn hw) (include_collapse hn hw)
    (collapse_include hn hw)

/-- The right-angled presentation of the group with relators (16). -/
def toArtin (hn : 2 ≤ n) (hw : n ≤ p ∨ n+5 ≤ 2*p) :
    Ladder p n ≃* RightAngled (n-1) :=
  (toReduced hn hw).trans (presentation p n)

theorem toArtin_preferred (hn : 2 ≤ n) (hw : n ≤ p ∨ n+5 ≤ 2*p) (i : Index (n-1)) :
    toArtin hn hw (preferred p n i) = encode (n-p) (right (n-1)) i.val := by
  have he : includeBase hn hw (PresentedGroup.of i) = preferred p n i :=
    PresentedGroup.toGroup.of _
  have hi := DFunLike.congr_fun (collapse_include hn hw) (PresentedGroup.of i)
  change collapse p n (includeBase hn hw (PresentedGroup.of i)) = PresentedGroup.of i at hi
  change presentation p n (collapse p n (preferred p n i)) = _
  rw [← he,hi,presentation_apply]

end TopComb.LadderGroup
