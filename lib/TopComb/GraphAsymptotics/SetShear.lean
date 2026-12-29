module

public import Mathlib.Data.Multiset.Antidiagonal
public import TopComb.GraphAsymptotics.BaseEstimate

/-!
# A change of coordinates for two multisets

The free module on the tuples of words and multisets is a module over a polynomial ring: the
variable `x_{m, l}` acts by the addition of the letter `l` to the multiset `m`. For two different
multisets `m₁` and `m₂` this file studies the substitution `x_{m₁, l} ↦ x_{m₁, l} - x_{m₂, l}`. It
is an automorphism that commutes with the addition of letters at all components except `m₁`, and it
changes the addition of a letter at `m₁` into the difference of the additions at `m₁` and `m₂`. So a
link between `m₁` and `m₂` becomes an action at `m₁` alone.

## Main definitions

* `TopComb.GraphAsymptotics.WordsAndSets.shear`: the substitution.
* `TopComb.GraphAsymptotics.EndPlacement.isolate`: the placement of ends in which one end remains at
  the multiset `m₁`, and the linked end at `m₂` has no component.

## Main results

* `TopComb.GraphAsymptotics.WordsAndSets.shear_addLetter`,
  `TopComb.GraphAsymptotics.WordsAndSets.shear_addLetter_of_ne`: the two properties of the
  substitution.
* `TopComb.GraphAsymptotics.EndPlacement.exists_iso_isolate`: **the change of coordinates** as an
  isomorphism of letter modules.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Section 6.
-/

@[expose] public section

noncomputable section

open CategoryTheory Function
open scoped Classical

universe u

namespace TopComb.GraphAsymptotics

variable {W M : Type u} {I : Type} {F : Type u} [Field F]

namespace WordsAndSets

variable {m₁ m₂ : M} {l : I} {p : WordsAndSets W M I} (σ : F)

/-! ### The substitution on all tuples -/

variable (F) in
/-- The linear map that adds the letter `l` at the end `x`. -/
def addLinear (x : ComponentEnd W M) (l : I) :
    (WordsAndSets W M I →₀ F) →ₗ[F] WordsAndSets W M I →₀ F :=
  Finsupp.lmapDomain F F (addLetter x l)

theorem addLinear_single (x : ComponentEnd W M) (l : I) (p : WordsAndSets W M I) (r : F) :
    addLinear F x l (Finsupp.single p r) = Finsupp.single (addLetter x l p) r :=
  Finsupp.mapDomain_single

/-- The tuple with the multiset `s` at `m₁`, and with the elements of `t` added at `m₂`. -/
def moveSet (m₁ m₂ : M) (p : WordsAndSets W M I) (s t : Multiset I) : WordsAndSets W M I :=
  ⟨p.word, update (update p.set m₂ (p.set m₂ + t)) m₁ s⟩

theorem moveSet_cons_left (l : I) (s t : Multiset I) :
    moveSet m₁ m₂ (addLetter (.inr m₁) l p) (l ::ₘ s) t =
      addLetter (.inr m₁) l (moveSet m₁ m₂ p s t) := by
  refine WordsAndSets.ext rfl (funext fun m => ?_)
  by_cases h1 : m = m₁
  · subst h1
    simp [moveSet, addLetter]
  · by_cases h2 : m = m₂
    · subst h2
      simp [moveSet, addLetter, h1]
    · simp [moveSet, addLetter, h1, h2]

theorem moveSet_cons_right (hm : m₁ ≠ m₂) (l : I) (s t : Multiset I) :
    moveSet m₁ m₂ (addLetter (.inr m₁) l p) s (l ::ₘ t) =
      addLetter (.inr m₂) l (moveSet m₁ m₂ p s t) := by
  refine WordsAndSets.ext rfl (funext fun m => ?_)
  by_cases h1 : m = m₁
  · subst h1
    simp [moveSet, addLetter, hm]
  · by_cases h2 : m = m₂
    · subst h2
      simp [moveSet, addLetter, h1]
    · simp [moveSet, addLetter, h1, h2]

theorem moveSet_addLetter_of_ne {x : ComponentEnd W M} (hx : x ≠ .inr m₁) (l : I)
    (s t : Multiset I) :
    moveSet m₁ m₂ (addLetter x l p) s t = addLetter x l (moveSet m₁ m₂ p s t) := by
  rcases x with ⟨w, _ | _⟩ | m'
  · rfl
  · rfl
  · have h0 : m' ≠ m₁ := fun h => hx (congrArg _ h)
    refine WordsAndSets.ext rfl (funext fun m => ?_)
    by_cases h1 : m = m₁
    · subst h1
      simp [moveSet, addLetter, h0.symm]
    · by_cases h2 : m = m₂
      · subst h2
        by_cases h3 : m = m'
        · subst h3
          simp [moveSet, addLetter, h1]
        · simp [moveSet, addLetter, h1, h3]
      · by_cases h3 : m = m'
        · subst h3
          simp [moveSet, addLetter, h1, h2]
        · simp [moveSet, addLetter, h1, h2, h3]

theorem addLetter_set_of_ne {x : ComponentEnd W M} (hx : x ≠ .inr m₁) (l : I) :
    (addLetter x l p).set m₁ = p.set m₁ := by
  rcases x with ⟨w, _ | _⟩ | m'
  · rfl
  · rfl
  · exact update_of_ne (fun h => hx (congrArg _ h.symm)) _ _

/-- The content of a tuple in which one multiset is replaced. -/
theorem content_update_add [Finite M] (p : WordsAndSets W M I) (m : M) (s : Multiset I) :
    (⟨p.word, update p.set m s⟩ : WordsAndSets W M I).content + p.set m = p.content + s := by
  cases nonempty_fintype M
  simp only [content, finsum_eq_sum_of_fintype (α := M)]
  rw [Finset.sum_update_of_mem (Finset.mem_univ m), ← Finset.sum_sdiff (Finset.subset_univ {m}),
    Finset.sum_singleton]
  abel

theorem content_moveSet [Finite M] (hm : m₁ ≠ m₂) {s t : Multiset I} (h : s + t = p.set m₁) :
    (moveSet m₁ m₂ p s t).content = p.content := by
  let q : WordsAndSets W M I := ⟨p.word, update p.set m₂ (p.set m₂ + t)⟩
  have h1 : q.content = p.content + t := add_right_cancel (b := p.set m₂)
    ((content_update_add p m₂ _).trans (by abel))
  have h2 : q.set m₁ = p.set m₁ := update_of_ne hm _ _
  have h3 := content_update_add q m₁ s
  refine add_right_cancel (b := p.set m₁) ((h2 ▸ h3).trans ?_)
  rw [h1, ← h]
  abel

/-- The image of a tuple under the substitution `x_{m₁, l} ↦ x_{m₁, l} + σ * x_{m₂, l}`: the sum
over all ways to divide the multiset at `m₁` into two parts, of which the second one is moved to
`m₂`. -/
def shearSum (m₁ m₂ : M) (p : WordsAndSets W M I) : WordsAndSets W M I →₀ F :=
  ((p.set m₁).antidiagonal.map fun z =>
    Finsupp.single (moveSet m₁ m₂ p z.1 z.2) (σ ^ Multiset.card z.2)).sum

/-- **The substitution** `x_{m₁, l} ↦ x_{m₁, l} + σ * x_{m₂, l}` on the free module on the tuples of
words and multisets. -/
def shear (m₁ m₂ : M) : (WordsAndSets W M I →₀ F) →ₗ[F] WordsAndSets W M I →₀ F :=
  Finsupp.linearCombination F (shearSum σ m₁ m₂)

theorem shear_single (p : WordsAndSets W M I) (r : F) :
    shear σ m₁ m₂ (Finsupp.single p r) = r • shearSum σ m₁ m₂ p :=
  Finsupp.linearCombination_single _ _ _

theorem map_multiset_sum_single {V : Type*} [AddCommMonoid V] [Module F V]
    (f : (WordsAndSets W M I →₀ F) →ₗ[F] V) (s : Multiset (Multiset I × Multiset I))
    (g : Multiset I × Multiset I → WordsAndSets W M I →₀ F) :
    f (s.map g).sum = (s.map fun z => f (g z)).sum := by
  rw [map_multiset_sum, Multiset.map_map]
  rfl

/-- **A letter at `m₁`** is changed into the letter at `m₁` plus `σ` times the letter at `m₂`. -/
theorem shear_addLetter (hm : m₁ ≠ m₂) (l : I) (v : WordsAndSets W M I →₀ F) :
    shear σ m₁ m₂ (addLinear F (.inr m₁) l v) =
      addLinear F (.inr m₁) l (shear σ m₁ m₂ v) +
        σ • addLinear F (.inr m₂) l (shear σ m₁ m₂ v) := by
  suffices h : (shear σ m₁ m₂).comp (addLinear F (.inr m₁) l) =
      (addLinear F (.inr m₁) l).comp (shear σ m₁ m₂) +
        σ • (addLinear F (.inr m₂) l).comp (shear σ m₁ m₂) from LinearMap.congr_fun h v
  refine Finsupp.lhom_ext fun p r => ?_
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, addLinear_single,
    shear_single, map_smul, smul_comm σ r]
  rw [← smul_add]
  refine congrArg (r • ·) ?_
  have h1 : (addLetter (.inr m₁) l p : WordsAndSets W M I).set m₁ = l ::ₘ p.set m₁ :=
    update_self _ _ _
  rw [shearSum, h1, Multiset.antidiagonal_cons, Multiset.map_add, Multiset.sum_add, shearSum,
    map_multiset_sum_single, map_multiset_sum_single, Multiset.smul_sum, add_comm, Multiset.map_map,
    Multiset.map_map, Multiset.map_map]
  refine congrArg₂ (· + ·) (congrArg _ (Multiset.map_congr rfl fun z _ => ?_))
    (congrArg _ (Multiset.map_congr rfl fun z _ => ?_))
  · rw [addLinear_single, ← moveSet_cons_left]
    rfl
  · rw [Function.comp_apply, Function.comp_apply, addLinear_single, ← moveSet_cons_right hm,
      Finsupp.smul_single, Prod.map_snd, Prod.map_fst, Multiset.card_cons, pow_succ', id]
    rfl

/-- **A letter at another component** is not changed. -/
theorem shear_addLetter_of_ne {x : ComponentEnd W M} (hx : x ≠ .inr m₁) (l : I)
    (v : WordsAndSets W M I →₀ F) :
    shear σ m₁ m₂ (addLinear F x l v) = addLinear F x l (shear σ m₁ m₂ v) := by
  suffices h : (shear σ m₁ m₂).comp (addLinear F x l) = (addLinear F x l).comp (shear σ m₁ m₂) from
    LinearMap.congr_fun h v
  refine Finsupp.lhom_ext fun p r => ?_
  simp only [LinearMap.comp_apply, addLinear_single, shear_single, map_smul]
  refine congrArg (r • ·) ?_
  rw [shearSum, addLetter_set_of_ne hx, shearSum, map_multiset_sum_single]
  refine congrArg _ (Multiset.map_congr rfl fun z _ => ?_)
  rw [addLinear_single, moveSet_addLetter_of_ne hx]

/-- The substitution fixes the tuples with an empty multiset at `m₁`. -/
theorem shear_single_of_eq_zero (h : p.set m₁ = 0) (r : F) :
    shear σ m₁ m₂ (Finsupp.single p r) = Finsupp.single p r := by
  have h1 : moveSet m₁ m₂ p 0 0 = p := by
    refine WordsAndSets.ext rfl ?_
    change update (update p.set m₂ (p.set m₂ + 0)) m₁ 0 = p.set
    rw [add_zero, update_eq_self, ← h, update_eq_self]
  rw [shear_single, shearSum, h, Multiset.antidiagonal_zero, Multiset.map_singleton,
    Multiset.sum_singleton, h1, Multiset.card_zero, pow_zero, Finsupp.smul_single, smul_eq_mul,
    mul_one]

/-- **The inverse substitution.** -/
theorem shear_neg_shear (hm : m₁ ≠ m₂) (v : WordsAndSets W M I →₀ F) :
    shear (-σ) m₁ m₂ (shear σ m₁ m₂ v) = v := by
  suffices h : ∀ (s : Multiset I) (p : WordsAndSets W M I), p.set m₁ = s → ∀ r : F,
      shear (-σ) m₁ m₂ (shear σ m₁ m₂ (Finsupp.single p r)) = Finsupp.single p r from
    LinearMap.congr_fun (f := (shear (-σ) m₁ m₂).comp (shear σ m₁ m₂)) (g := .id)
      (Finsupp.lhom_ext fun p r => h _ p rfl r) v
  intro s
  induction s using Multiset.induction_on with
  | empty => intro p hp r; rw [shear_single_of_eq_zero _ hp, shear_single_of_eq_zero _ hp]
  | cons l s ih =>
    intro p hp r
    let q : WordsAndSets W M I := ⟨p.word, update p.set m₁ s⟩
    have hq : addLetter (.inr m₁) l q = p := by
      refine WordsAndSets.ext rfl ?_
      change update (update p.set m₁ s) m₁ (l ::ₘ update p.set m₁ s m₁) = p.set
      rw [update_self, update_idem, ← hp, update_eq_self]
    rw [← hq, ← addLinear_single, shear_addLetter σ hm, map_add, map_smul, shear_addLetter _ hm,
      shear_addLetter_of_ne _ (fun h => hm (Sum.inr_injective h).symm), ih q (update_self _ _ _) r]
    simp

/-! ### The substitution for a given content -/

variable (F) in
/-- The inclusion of the free module on the tuples with content `c`. -/
def partIncl (c : Multiset I) : (Part W M c →₀ F) →ₗ[F] WordsAndSets W M I →₀ F :=
  Finsupp.lmapDomain F F Subtype.val

theorem partIncl_injective (c : Multiset I) :
    Injective (partIncl F c : (Part W M c →₀ F) → WordsAndSets W M I →₀ F) :=
  Finsupp.mapDomain_injective Subtype.val_injective

variable {c : Multiset I}

theorem partIncl_single (p : Part W M c) (r : F) :
    partIncl F c (Finsupp.single p r) = Finsupp.single p.1 r := Finsupp.mapDomain_single

theorem shear_partIncl_mem_range [Finite M] (hm : m₁ ≠ m₂) (v : Part W M c →₀ F) :
    shear σ m₁ m₂ (partIncl F c v) ∈ LinearMap.range (partIncl F c) := by
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]; exact zero_mem _
  | add v v' h h' => rw [map_add, map_add]; exact add_mem h h'
  | single p r =>
    rw [partIncl_single, shear_single, shearSum]
    refine Submodule.smul_mem _ _ (multiset_sum_mem _ fun v hv => ?_)
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hv
    exact ⟨Finsupp.single ⟨_, (content_moveSet hm (Multiset.mem_antidiagonal.1 hz)).trans p.2⟩ _,
      partIncl_single _ _⟩

variable [Finite M]

/-- The substitution on the free module on the tuples with content `c`, as a linear map. -/
def partShearMap (hm : m₁ ≠ m₂) (c : Multiset I) : (Part W M c →₀ F) →ₗ[F] Part W M c →₀ F :=
  (LinearEquiv.ofInjective _ (partIncl_injective c)).symm.toLinearMap.comp
    (((shear σ m₁ m₂).comp (partIncl F c)).codRestrict _ (shear_partIncl_mem_range σ hm))

theorem partIncl_partShearMap (hm : m₁ ≠ m₂) (v : Part W M c →₀ F) :
    partIncl F c (partShearMap σ hm c v) = shear σ m₁ m₂ (partIncl F c v) :=
  congrArg Subtype.val ((LinearEquiv.ofInjective _ (partIncl_injective c)).apply_symm_apply
    ⟨_, shear_partIncl_mem_range σ hm v⟩)

theorem partShearMap_neg (hm : m₁ ≠ m₂) (v : Part W M c →₀ F) :
    partShearMap (-σ) hm c (partShearMap σ hm c v) = v := partIncl_injective c (by
  rw [partIncl_partShearMap, partIncl_partShearMap, shear_neg_shear σ hm])

/-- **The substitution** on the free module on the tuples with content `c`. -/
def partShear (hm : m₁ ≠ m₂) (c : Multiset I) : (Part W M c →₀ F) ≃ₗ[F] Part W M c →₀ F :=
  LinearEquiv.ofLinearMap (partShearMap σ hm c) (partShearMap (-σ) hm c)
    (LinearMap.ext fun v => by simpa using partShearMap_neg (-σ) hm v)
    (LinearMap.ext fun v => partShearMap_neg σ hm v)

theorem partIncl_partShear (hm : m₁ ≠ m₂) (v : Part W M c →₀ F) :
    partIncl F c (partShear σ hm c v) = shear σ m₁ m₂ (partIncl F c v) :=
  partIncl_partShearMap σ hm v

end WordsAndSets

/-! ### The change of coordinates for letter modules -/

namespace EndPlacement

open WordsAndSets

variable {X : Type u} (ε : EndPlacement X W M) {m₁ m₂ : M} {h₁ h₂ : X}

/-- **The isolation of a multiset.** The end `h₁` belongs to the multiset `m₁`, and the end `h₂` and
the other ends of `ε` at `m₁` have no component. -/
def isolate (m₁ : M) (h₁ h₂ : X) : EndPlacement X W M where
  place x := if x = h₁ then some (.inr m₁) else
    if x = h₂ ∨ ε.place x = some (.inr m₁) then none else ε.place x
  eq_of_eq {h h' x} h1 h2 := by
    have key {h : X} (h1 : (if h = h₁ then some (.inr m₁) else
        if h = h₂ ∨ ε.place h = some (.inr m₁) then none else ε.place h) =
          (some (.inl x) : Option (ComponentEnd W M))) : ε.place h = some (.inl x) := by
      split_ifs at h1
      · cases h1
      · exact h1
    exact ε.eq_of_eq (key h1) (key h2)

/-- The ends for which the placement is changed by the isolation. -/
def isolatedEnds (m₁ : M) (h₂ : X) : Set X := {x | x = h₂ ∨ ε.place x = some (.inr m₁)}

theorem isolate_place_self : (ε.isolate m₁ h₁ h₂).place h₁ = some (.inr m₁) := ite_eq_left rfl

variable {ε}

theorem isolate_place_of_mem (h : h₁ ≠ h₂) : (ε.isolate m₁ h₁ h₂).place h₂ = none :=
  (ite_eq_right h.symm).trans (ite_eq_left (Or.inl rfl))

theorem isolate_place_of_notMem (hx : ε.place h₁ = some (.inr m₁)) {x : X}
    (h : x ∉ ε.isolatedEnds m₁ h₂) : (ε.isolate m₁ h₁ h₂).place x = ε.place x :=
  (ite_eq_right fun h1 : x = h₁ => h (Or.inr (h1 ▸ hx))).trans (ite_eq_right h)

theorem ne_of_notMem_isolatedEnds {x : X} (h : x ∉ ε.isolatedEnds m₁ h₂) {y : ComponentEnd W M}
    (hy : ε.place x = some y) : y ≠ .inr m₁ := fun h1 => h (Or.inr (hy.trans (congrArg _ h1)))

variable [Fintype X] [Finite W] [Finite M] {c d : LetterContent X I}

theorem partIncl_partModule_map (ε : EndPlacement X W M) (w : c ⟶ d)
    (hw : ∀ h, ε.place h = none → w.word h = []) (v : Part W M c.content →₀ F) :
    partIncl F d.content ((ε.partModule I F).map w v) =
      Finsupp.lmapDomain F F (ε.act w.word) (partIncl F c.content v) := by
  rw [ε.partModule_map w hw]
  exact (Finsupp.mapDomain_comp (f := ε.partAct w hw) (g := Subtype.val) (v := v)).symm.trans
    (Finsupp.mapDomain_comp (f := Subtype.val) (g := ε.act w.word) (v := v))

/-- The action of one letter at an end with a component. -/
theorem partIncl_partModule_map_hom (ε : EndPlacement X W M) {h : X} {x : ComponentEnd W M}
    (hx : ε.place h = some x) (i : LetterIndex c) (v : Part W M i.rest.content →₀ F) :
    partIncl F c.content ((ε.partModule I F).map (i.hom h) v) =
      addLinear F x i.letter (partIncl F i.rest.content v) := by
  rw [partIncl_partModule_map ε (i.hom h) fun h' hh => ?_, ε.act_eq_addLetters h fun h' hh => ?_,
    LetterIndex.hom_word, ite_eq_left rfl, hx]
  · rfl
  · rw [LetterIndex.hom_word, ite_eq_right hh]
  · rw [LetterIndex.hom_word, ite_eq_right]
    rintro rfl
    cases hx.symm.trans hh

/-- The letters at an end without a component act as zero. -/
theorem partModule_map_hom_eq_zero (ε : EndPlacement X W M) {h : X} (hx : ε.place h = none)
    (i : LetterIndex c) : (ε.partModule I F).map (i.hom h) = 0 :=
  ε.partModule_map_eq_zero _ fun h1 => List.cons_ne_nil i.letter []
    (((ite_eq_left rfl).symm.trans (i.hom_word h h).symm).trans (h1 h hx))

omit [Finite W] [Finite M] in
/-- The words at the ends that are not changed by the isolation act in the same way. -/
theorem isolate_act (hx : ε.place h₁ = some (.inr m₁)) {w : X → List I}
    (hw : ∀ h ∈ ε.isolatedEnds m₁ h₂, w h = []) :
    (ε.isolate m₁ h₁ h₂).act w = ε.act w := by
  refine Finset.noncommProd_congr rfl (fun h _ => ?_) _
  by_cases h1 : h ∈ ε.isolatedEnds m₁ h₂
  · rw [hw h h1, addLetters_nil, addLetters_nil]
  · rw [isolate_place_of_notMem hx h1]

omit [Finite W] [Finite M] in
/-- The substitution commutes with the words at the ends that are not changed. -/
theorem shear_lmapDomain_act (σ : F) {w : X → List I}
    (hw : ∀ h ∈ ε.isolatedEnds m₁ h₂, w h = []) (v : WordsAndSets W M I →₀ F) :
    shear σ m₁ m₂ (Finsupp.lmapDomain F F (ε.act w) v) =
      Finsupp.lmapDomain F F (ε.act w) (shear σ m₁ m₂ v) := by
  let S : Submonoid (Function.End (WordsAndSets W M I)) :=
    { carrier := {f | ∀ v, shear σ m₁ m₂ (Finsupp.lmapDomain F F f v) =
        Finsupp.lmapDomain F F f (shear σ m₁ m₂ v)}
      one_mem' := fun v => by
        have (v : WordsAndSets W M I →₀ F) : Finsupp.lmapDomain F F
          (1 : Function.End (WordsAndSets W M I)) v = v := Finsupp.mapDomain_id
        rw [this, this]
      mul_mem' := fun {f g} hf hg v => by
        have (v : WordsAndSets W M I →₀ F) : Finsupp.lmapDomain F F (f * g) v =
            Finsupp.lmapDomain F F f (Finsupp.lmapDomain F F g v) := Finsupp.mapDomain_comp
        rw [this, this, hf, hg] }
  refine (S.noncommProd_mem Finset.univ _ (ε.pairwise_commute _ w) fun h _ => ?_) v
  by_cases h1 : h ∈ ε.isolatedEnds m₁ h₂
  · rw [hw h h1, addLetters_nil]
    exact S.one_mem
  · rcases h2 : ε.place h with _ | y
    · rw [addLetters_none]
      exact S.one_mem
    · induction w h with
      | nil => exact S.one_mem
      | cons l u ih =>
        exact S.mul_mem (x := addLetter y l) (y := addLetters (some y) u)
          (shear_addLetter_of_ne σ (ne_of_notMem_isolatedEnds h1 h2) l) ih

variable (I)

/-- **The change of coordinates.** Let the end `h₁` belong to the multiset `m₁`, and let `h₂` belong
to another multiset `m₂`. After the letters at `h₂` and at the ends of `m₁` have been killed, the
module of tuples is isomorphic to the module for the placement in which `h₁` belongs to `m₁`, and
`h₂` and the other ends at `m₁` have no component. The isomorphism changes the action at `h₁` into
the difference of the actions at `h₁` and `h₂`. -/
theorem exists_iso_isolate (hm : m₁ ≠ m₂) (hx : ε.place h₁ = some (.inr m₁))
    (hx' : ε.place h₂ = some (.inr m₂)) :
    ∃ e : (killEnds (ε.isolatedEnds m₁ h₂)).obj ((ε.isolate m₁ h₁ h₂).partModule I F) ≅
        (killEnds (ε.isolatedEnds m₁ h₂)).obj (ε.partModule I F),
      ∀ (c : LetterContent X I) (i : LetterIndex c),
        ((ε.isolate m₁ h₁ h₂).partModule I F).map (i.hom h₁) ≫ e.hom.app c =
          e.hom.app i.rest ≫
            ((ε.partModule I F).map (i.hom h₁) - (ε.partModule I F).map (i.hom h₂)) ∧
        ((ε.isolate m₁ h₁ h₂).partModule I F).map (i.hom h₂) = 0 := by
  have hne : h₁ ≠ h₂ := fun h => by
    rw [h, hx'] at hx
    exact hm (Sum.inr_injective (Option.some_injective _ hx)).symm
  let Θ (c : LetterContent X I) := (partShear (F := F) (W := W) (-1) hm c.content).toModuleIso
  refine ⟨NatIso.ofComponents (fun c => Θ c) fun {c d} w => ?_, fun c i => ⟨?_, ?_⟩⟩
  · by_cases hw : ∀ h ∈ ε.isolatedEnds m₁ h₂, w.word h = []
    · refine (congrArg (· ≫ (Θ d).hom) (killEnds_obj_map w hw)).trans ?_
      refine Eq.trans ?_ (congrArg ((Θ c).hom ≫ ·) (killEnds_obj_map w hw)).symm
      by_cases h0 : ∀ h, ε.place h = none → w.word h = []
      · have h0' (h) (hh : (ε.isolate m₁ h₁ h₂).place h = none) : w.word h = [] := by
          by_cases h1 : h ∈ ε.isolatedEnds m₁ h₂
          · exact hw h h1
          · exact h0 h ((isolate_place_of_notMem hx h1).symm.trans hh)
        refine ModuleCat.hom_ext (LinearMap.ext fun v => partIncl_injective d.content ?_)
        refine (partIncl_partShear (-1) hm _).trans ?_
        refine (congrArg _ (partIncl_partModule_map _ w h0' v)).trans ?_
        rw [isolate_act hx hw, shear_lmapDomain_act (-1) hw]
        exact ((partIncl_partModule_map ε w h0 _).trans
          (congrArg _ (partIncl_partShear (-1) hm v))).symm
      · have h0' : ¬∀ h, (ε.isolate m₁ h₁ h₂).place h = none → w.word h = [] := fun h1 =>
          h0 fun h hh => by
            by_cases h2 : h ∈ ε.isolatedEnds m₁ h₂
            · exact hw h h2
            · exact h1 h ((isolate_place_of_notMem hx h2).trans hh)
        rw [partModule_map_eq_zero _ w h0, partModule_map_eq_zero _ w h0']
        exact Limits.zero_comp.trans Limits.comp_zero.symm
    · refine (congrArg (· ≫ (Θ d).hom) (killEnds_obj_map_eq_zero w hw)).trans ?_
      refine Eq.trans ?_ (congrArg ((Θ c).hom ≫ ·) (killEnds_obj_map_eq_zero w hw)).symm
      exact Limits.zero_comp.trans Limits.comp_zero.symm
  · refine ModuleCat.hom_ext (LinearMap.ext fun v => partIncl_injective c.content ?_)
    refine (partIncl_partShear (-1) hm _).trans ?_
    refine (congrArg _ (partIncl_partModule_map_hom _ ε.isolate_place_self i v)).trans ?_
    refine (shear_addLetter (-1) hm i.letter _).trans ?_
    have h1 := partIncl_partShear (-1) hm v
    refine Eq.trans ?_ (map_sub (partIncl F c.content) _ _).symm
    refine Eq.trans ?_ (congrArg₂ (· - ·) (partIncl_partModule_map_hom ε hx i _)
      (partIncl_partModule_map_hom ε hx' i _)).symm
    refine Eq.trans ?_ (congrArg₂ (· - ·) (congrArg _ h1) (congrArg _ h1)).symm
    rw [neg_one_smul, sub_eq_add_neg]
  · exact partModule_map_hom_eq_zero _ (isolate_place_of_mem hne) i

end EndPlacement

end TopComb.GraphAsymptotics
