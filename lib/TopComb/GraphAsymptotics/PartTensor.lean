module

public import TopComb.GraphAsymptotics.StarModules

/-!
# Tensor products of modules of tuples

Let the words and the multisets of a system of components be divided into two parts. Then the tuples
for the system are the pairs of tuples for the two parts, and the letter module of tuples is the
tensor product of the modules for the two parts.

## Main definitions

* `TopComb.GraphAsymptotics.WordsAndSets.restrict`: the restriction of a tuple to a part of the
  components.
* `TopComb.GraphAsymptotics.EndPlacement.IsPart`: a placement of ends that is a part of another
  placement.

## Main results

* `TopComb.GraphAsymptotics.EndPlacement.IsPart.restrict_act`: the restriction is compatible with
  the letters.
* `TopComb.GraphAsymptotics.EndPlacement.nonempty_partModule_iso`: the module of tuples for other
  index sets of the components.
* `TopComb.GraphAsymptotics.EndPlacement.nonempty_tensor_partModule_iso`: **the module of tuples as
  a tensor product.**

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

variable {X W M W₁ M₁ W₂ M₂ : Type u} {I : Type}

/-- The ends of the components in a part of the system. -/
def ComponentEnd.mapPart (a : W₁ → W) (b : M₁ → M) : ComponentEnd W₁ M₁ → ComponentEnd W M :=
  Sum.map (Prod.map a id) b

namespace WordsAndSets

/-- **The restriction of a tuple** to a part of the components. -/
def restrict (a : W₁ → W) (b : M₁ → M) (p : WordsAndSets W M I) : WordsAndSets W₁ M₁ I :=
  ⟨p.word ∘ a, p.set ∘ b⟩

variable {a : W₁ → W} {b : M₁ → M}

theorem restrict_addLetter (ha : Injective a) (hb : Injective b) (y : ComponentEnd W₁ M₁) (l : I)
    (p : WordsAndSets W M I) :
    restrict a b (addLetter (y.mapPart a b) l p) = addLetter y l (restrict a b p) := by
  rcases y with ⟨i, _ | _⟩ | m
  · exact WordsAndSets.ext (update_comp_eq_of_injective _ ha _ _) rfl
  · exact WordsAndSets.ext (update_comp_eq_of_injective _ ha _ _) rfl
  · exact WordsAndSets.ext rfl (update_comp_eq_of_injective _ hb _ _)

theorem restrict_addLetter_of_ne {x : ComponentEnd W M}
    (h : ∀ y : ComponentEnd W₁ M₁, x.component ≠ (y.mapPart a b).component) (l : I)
    (p : WordsAndSets W M I) : restrict a b (addLetter x l p) = restrict a b p := by
  rcases x with ⟨i, _ | _⟩ | m
  · exact WordsAndSets.ext (update_comp_eq_of_notMem_range _ _ fun ⟨j, hj⟩ =>
      h (.inl (j, true)) (congrArg Sum.inl hj.symm)) rfl
  · exact WordsAndSets.ext (update_comp_eq_of_notMem_range _ _ fun ⟨j, hj⟩ =>
      h (.inl (j, true)) (congrArg Sum.inl hj.symm)) rfl
  · exact WordsAndSets.ext rfl (update_comp_eq_of_notMem_range _ _ fun ⟨j, hj⟩ =>
      h (.inr j) (congrArg Sum.inr hj.symm))

theorem content_restrict_of_bijective (ha : Bijective a) (hb : Bijective b)
    (p : WordsAndSets W M I) : (restrict a b p).content = p.content :=
  congrArg₂ (· + ·) (finsum_comp (g := fun i => (p.word i : Multiset I)) a ha)
    (finsum_comp (g := p.set) b hb)

variable {a₂ : W₂ → W} {b₂ : M₂ → M} [Finite W₁] [Finite M₁] [Finite W₂] [Finite M₂]

/-- The content is the sum of the contents of the two parts. -/
theorem content_eq_add_restrict (ha : Bijective (Sum.elim a a₂)) (hb : Bijective (Sum.elim b b₂))
    (p : WordsAndSets W M I) :
    p.content = (restrict a b p).content + (restrict a₂ b₂ p).content := by
  have h {J K L : Type u} [Finite J] [Finite K] {g : J → L} {g' : K → L}
      (hg : Bijective (Sum.elim g g')) (z : L → Multiset I) :
      ∑ᶠ i, z i = ∑ᶠ i, z (g i) + ∑ᶠ i, z (g' i) := by
    cases nonempty_fintype J
    cases nonempty_fintype K
    rw [← finsum_comp (g := z) _ hg, finsum_eq_sum_of_fintype, Fintype.sum_sum_type,
      finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    rfl
  exact (congrArg₂ (· + ·) (h ha fun i => (p.word i : Multiset I)) (h hb p.set)).trans
    (add_add_add_comm _ _ _ _)

omit [Finite W₁] [Finite M₁] [Finite W₂] [Finite M₂] in
/-- A tuple is determined by its two parts, and the parts are arbitrary. -/
theorem bijective_restrict (ha : Bijective (Sum.elim a a₂)) (hb : Bijective (Sum.elim b b₂)) :
    Bijective fun p : WordsAndSets W M I => (restrict a b p, restrict a₂ b₂ p) := by
  let e := Equiv.ofBijective _ ha
  let e' := Equiv.ofBijective _ hb
  refine ⟨fun p q h => ?_, fun ⟨q, q'⟩ => ?_⟩
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    refine WordsAndSets.ext (funext fun i => ?_) (funext fun m => ?_)
    · obtain ⟨i | i, rfl⟩ := ha.2 i
      exacts [congrFun (congrArg word h1) i, congrFun (congrArg word h2) i]
    · obtain ⟨m | m, rfl⟩ := hb.2 m
      exacts [congrFun (congrArg set h1) m, congrFun (congrArg set h2) m]
  · refine ⟨⟨Sum.elim q.word q'.word ∘ e.symm, Sum.elim q.set q'.set ∘ e'.symm⟩, Prod.ext ?_ ?_⟩
    · exact WordsAndSets.ext (funext fun i => congrArg _ (e.symm_apply_apply (.inl i)))
        (funext fun m => congrArg _ (e'.symm_apply_apply (.inl m)))
    · exact WordsAndSets.ext (funext fun i => congrArg _ (e.symm_apply_apply (.inr i)))
        (funext fun m => congrArg _ (e'.symm_apply_apply (.inr m)))

end WordsAndSets

namespace EndPlacement

open WordsAndSets

/-- **Parts of a placement**: the components of `ε'` are the components of `ε` in the images of `a`
and `b`, and an end belongs to a component of `ε'` if and only if its component for `ε` is in the
image. -/
structure IsPart (ε' : EndPlacement X W₁ M₁) (ε : EndPlacement X W M) (a : W₁ → W) (b : M₁ → M) :
    Prop where
  injective_left : Injective a
  injective_right : Injective b
  place_of_some : ∀ {x y}, ε'.place x = some y → ε.place x = some (y.mapPart a b)
  ne_of_none : ∀ {x z}, ε'.place x = none → ε.place x = some z →
    ∀ y : ComponentEnd W₁ M₁, z.component ≠ (y.mapPart a b).component

variable [Fintype X] {ε₁ : EndPlacement X W₁ M₁} {ε₂ : EndPlacement X W₂ M₂}
  {ε : EndPlacement X W M} {a : W₁ → W} {b : M₁ → M} {a₂ : W₂ → W} {b₂ : M₂ → M}

/-- **The restriction to a part is compatible with the letters.** -/
theorem IsPart.restrict_act (h : IsPart ε₁ ε a b) (w : X → List I) (p : WordsAndSets W M I) :
    restrict a b (ε.act w p) = ε₁.act w (restrict a b p) := by
  refine map_act ε (fun x p => ?_) p
  rcases h1 : ε₁.place x with _ | y
  · rw [addLetters_none]
    rcases h2 : ε.place x with _ | z
    · rw [addLetters_none]; rfl
    · induction w x with
      | nil => rfl
      | cons l u ih =>
        rw [addLetters_cons, restrict_addLetter_of_ne (h.ne_of_none h1 h2)]
        exact ih
  · rw [h.place_of_some h1]
    exact map_addLetters (restrict_addLetter h.injective_left h.injective_right y) _ p

variable [Finite W] [Finite M] [Finite W₁] [Finite M₁] [Finite W₂] [Finite M₂]
  (I) (F : Type u) [Field F]

/-- **The module of tuples for other index sets** of the words and the multisets. -/
theorem nonempty_partModule_iso (h : IsPart ε₁ ε a b) (ha : Bijective a) (hb : Bijective b)
    (h₀ : ∀ x, ε₁.place x = none → ε.place x = none) :
    Nonempty (ε.partModule I F ≅ ε₁.partModule I F) := by
  have hbij : Bijective (restrict (I := I) a b) := by
    refine ⟨fun p q h => WordsAndSets.ext (ha.2.injective_comp_right (congrArg word h))
      (hb.2.injective_comp_right (congrArg set h)), fun q => ?_⟩
    obtain ⟨u, hu⟩ := ha.1.surjective_comp_right (γ := List I) q.word
    obtain ⟨s, hs⟩ := hb.1.surjective_comp_right (γ := Multiset I) q.set
    exact ⟨⟨u, s⟩, WordsAndSets.ext hu hs⟩
  let e (c : LetterContent X I) : Part W M c.content ≃ Part W₁ M₁ c.content :=
    (Equiv.ofBijective _ hbij).subtypeEquiv fun p => by
      rw [Equiv.ofBijective_apply, content_restrict_of_bijective ha hb]
  refine ⟨NatIso.ofComponents (fun c => (Finsupp.domLCongr (e c)).toModuleIso) fun {c d} w => ?_⟩
  have h₀' (x) : ε₁.place x = none ↔ ε.place x = none := by
    refine ⟨h₀ x, fun h1 => ?_⟩
    rcases h2 : ε₁.place x with _ | y
    · rfl
    · cases h1.symm.trans (h.place_of_some h2)
  refine ModuleCat.hom_ext (Finsupp.lhom_ext fun p r => ?_)
  by_cases hw : ∀ x, ε.place x = none → w.word x = []
  · have hw' : ∀ x, ε₁.place x = none → w.word x = [] := fun x hx => hw x (h₀ x hx)
    refine (congrArg (Finsupp.domLCongr (M := F) (R := F) (e d))
      (ε.partModule_map_single w hw p r)).trans ?_
    refine (Finsupp.domLCongr_single (R := F) (e d) _ r).trans (Eq.trans ?_
      (congrArg ((ε₁.partModule I F).map w) (Finsupp.domLCongr_single (R := F) (e c) p r)).symm)
    exact (congrArg (Finsupp.single · r) (Subtype.ext (h.restrict_act w.word p.1))).trans
      (ε₁.partModule_map_single w hw' (e c p) r).symm
  · rw [partModule_map_eq_zero _ w hw, partModule_map_eq_zero _ w fun h1 => hw fun x hx =>
      h1 x ((h₀' x).2 hx), Limits.zero_comp, Limits.comp_zero]

/-- **The module of tuples as a tensor product**, if the components are divided into two parts. -/
theorem nonempty_tensor_partModule_iso (h₁ : IsPart ε₁ ε a b) (h₂ : IsPart ε₂ ε a₂ b₂)
    (ha : Bijective (Sum.elim a a₂)) (hb : Bijective (Sum.elim b b₂))
    (h₀ : ∀ x, ε₁.place x = none → ε₂.place x = none → ε.place x = none)
    (h : ∀ x, ε₁.place x ≠ none → ε₂.place x = none) :
    Nonempty ((ε₁.letterSet I).tensor.obj (ε₂.partModule I F) ≅ ε.partModule I F) := by
  let r := Equiv.ofBijective _ (bijective_restrict (I := I) ha hb)
  have hr (q : WordsAndSets W₁ M₁ I) (p : WordsAndSets W₂ M₂ I) :
      restrict a b (r.symm (q, p)) = q ∧ restrict a₂ b₂ (r.symm (q, p)) = p :=
    Prod.ext_iff.1 (r.apply_symm_apply (q, p))
  let Q := ε₁.letterSet I
  let g {c : LetterContent X I} (i : Q.Index c) (p : Part W₂ M₂ i.rest.content) :
      Part W M c.content := ⟨r.symm (i.elt, p.1), by
    refine (content_eq_add_restrict ha hb _).trans (Eq.trans ?_ i.add_eq)
    exact congrArg₂ (· + ·) (congrArg _ (hr _ _).1) ((congrArg _ (hr _ _).2).trans p.2)⟩
  have hg {c d : LetterContent X I} (w : c ⟶ d) (hw) (i : Q.Index c) (hw')
      (p : Part W₂ M₂ i.rest.content) :
      g (i.push w) (ε₂.partAct (i.pushHom w) hw' p) = ε.partAct w hw (g i p) := by
    refine Subtype.ext (r.symm_apply_eq.2 (Prod.ext ?_ ?_))
    · exact ((h₁.restrict_act _ _).trans (congrArg _ (hr _ _).1)).symm
    · refine Eq.trans ?_ ((h₂.restrict_act _ _).trans (congrArg _ (hr _ _).2)).symm
      exact congrFun (ε₂.act_congr fun x hx => offWord_of_notMem fun h' => hx (h x h')) _
  let φ : Q.tensor.obj (ε₂.partModule I F) ⟶ ε.partModule I F := LetterSet.descTensor
    (fun c i => ModuleCat.ofHom (Finsupp.lmapDomain F F (g i))) fun {c d} w i x => by
      have h3 : (ε₂.partModule I F).map (i.pushHom w) ≫
          ModuleCat.ofHom (Finsupp.lmapDomain F F (g (i.push w))) =
          ModuleCat.ofHom (Finsupp.lmapDomain F F (g i)) ≫ (ε.partModule I F).map w := by
        by_cases hw : ∀ x, ε.place x = none → w.word x = []
        · refine ModuleCat.hom_ext (Finsupp.lhom_ext fun p s => ?_)
          have hw' : ∀ x, ε₂.place x = none → (i.pushHom w).word x = [] := fun x hx => by
            by_cases h1 : ε₁.place x = none
            · exact (offWord_of_notMem (not_not.2 h1)).trans (hw x (h₀ x h1 hx))
            · exact offWord_of_mem h1
          refine (congrArg (Finsupp.lmapDomain F F (g (i.push w)))
            (ε₂.partModule_map_single (i.pushHom w) hw' p s)).trans ?_
          refine Finsupp.mapDomain_single.trans (Eq.trans ?_ (congrArg ((ε.partModule I F).map w)
            (Finsupp.mapDomain_single (f := g i) (a := p) (b := s))).symm)
          exact (congrArg (Finsupp.single · s) (hg w hw i hw' p)).trans
            (ε.partModule_map_single w hw (g i p) s).symm
        · refine (congrArg (· ≫ _) (partModule_map_eq_zero _ (i.pushHom w) fun h1 =>
            hw fun x hx => ?_)).trans (Limits.zero_comp.trans (Limits.comp_zero.symm.trans
              (congrArg (_ ≫ ·) (partModule_map_eq_zero _ w hw)).symm))
          have hx₁ : ε₁.place x = none := by
            rcases h2 : ε₁.place x with _ | y
            · rfl
            · cases hx.symm.trans (h₁.place_of_some h2)
          have hx₂ : ε₂.place x = none := by
            rcases h2 : ε₂.place x with _ | y
            · rfl
            · cases hx.symm.trans (h₂.place_of_some h2)
          exact (offWord_of_notMem (not_not.2 hx₁)).symm.trans (h1 x hx₂)
      exact ConcreteCategory.congr_hom h3 x
  have hφ {c : LetterContent X I} (i : Q.Index c) (p : Part W₂ M₂ i.rest.content) (s : F) :
      φ.app c (LetterSet.incl Q _ i (Finsupp.single p s : Part W₂ M₂ i.rest.content →₀ F)) =
        (Finsupp.single (g i p) s : Part W M c.content →₀ F) :=
    (LetterSet.descTensor_app_incl _ _ i _).trans Finsupp.mapDomain_single
  have key (c : LetterContent X I) : Bijective ((φ.app c).hom) := by
    let j (z : Part W M c.content) : Q.Index c := ⟨restrict a b z.1, ⟨(restrict a₂ b₂ z.1).content⟩,
      (content_eq_add_restrict ha hb z.1).symm.trans z.2⟩
    let ψ : (Part W M c.content →₀ F) →ₗ[F] Q.TensorModule (ε₂.partModule I F) c :=
      Finsupp.lsum F fun z => LinearMap.comp (M₂ := Part W₂ M₂ (j z).rest.content →₀ F)
        (LetterSet.incl Q (ε₂.partModule I F) (j z)) (Finsupp.lsingle ⟨restrict a₂ b₂ z.1, rfl⟩)
    have hψ (z : Part W M c.content) (s : F) : ψ (Finsupp.single z s) =
        LetterSet.incl Q (ε₂.partModule I F) (j z) (Finsupp.single ⟨restrict a₂ b₂ z.1, rfl⟩ s :
          Part W₂ M₂ (j z).rest.content →₀ F) := Finsupp.lsum_single _ _ _ _
    refine Function.bijective_iff_has_inverse.2 ⟨ψ, LinearMap.congr_fun (f := ψ.comp (φ.app c).hom)
      (g := LinearMap.id) ?_, LinearMap.congr_fun (f := (φ.app c).hom.comp ψ) (g := .id) ?_⟩
    · refine DirectSum.linearMap_ext F fun i => Finsupp.lhom_ext fun p s => ?_
      refine (congrArg ψ (hφ i p s)).trans ((hψ _ s).trans ?_)
      obtain ⟨q, ⟨m⟩, hm⟩ := i
      obtain ⟨p, hp⟩ := p
      obtain rfl : p.content = m := hp
      have h3 (q' : WordsAndSets W₁ M₁ I) (p' : WordsAndSets W₂ M₂ I) (h1 : q' = q) (h2 : p' = p)
          (h') : LetterSet.incl Q (ε₂.partModule I F) (⟨q', ⟨p'.content⟩, h'⟩ : Q.Index c)
            (Finsupp.single ⟨p', rfl⟩ s : Part W₂ M₂ p'.content →₀ F) =
          LetterSet.incl Q (ε₂.partModule I F) (⟨q, ⟨p.content⟩, hm⟩ : Q.Index c)
            (Finsupp.single ⟨p, rfl⟩ s : Part W₂ M₂ p.content →₀ F) := by
        subst h1 h2
        rfl
      exact h3 _ _ (hr q p).1 (hr q p).2 _
    · refine Finsupp.lhom_ext fun z s => ?_
      refine (congrArg (φ.app c) (hψ z s)).trans ((hφ (j z) _ s).trans ?_)
      exact congrArg (Finsupp.single · s) (Subtype.ext (r.symm_apply_apply z.1))
  have (c : LetterContent X I) : IsIso (φ.app c) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (key c)
  have : IsIso φ := NatIso.isIso_of_isIso_app φ
  exact ⟨asIso φ⟩

end EndPlacement

end TopComb.GraphAsymptotics
