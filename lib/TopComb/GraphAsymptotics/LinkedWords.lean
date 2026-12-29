module

public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import TopComb.GraphAsymptotics.ComponentLinks

/-!
# Words and multisets with linked ends

For a system of links between words and multisets, two tuples of words and multisets are related if
one arises from the other by moving letters along links, from one end of a link to the other end. If
the links have no circles, then the number of classes of tuples whose content is a set with `k`
elements is `mapWordCount m n k`, where `n` is the number of classes of linked components without a
multiset, and `m` is the number of classes with a multiset. The free module on the classes is the
cokernel of the differences of the actions of the two ends of the links.

In arXiv:2510.00201 the module `H_0` of the configuration spaces of a graph is described in this
way, by a decomposition of the graph at vertices of degree two.

## Main definitions

* `TopComb.GraphAsymptotics.ComponentLinks.LetterMove`: a letter is moved along a link.
* `TopComb.GraphAsymptotics.ComponentLinks.PartClass`: the classes of tuples with a given content.

## Main results

* `TopComb.GraphAsymptotics.ComponentLinks.card_partClass`: **the number of classes.**
* `TopComb.GraphAsymptotics.ComponentLinks.finrank_quotient_letterSub`: **the dimension of the
  cokernel** of the differences of the actions of the two ends of the links.

## References

* L. Hainaut, B. Knudsen, N. Wawrykow, *Representation asymptotics in the homology of pure graph
  braid groups*, arXiv:2510.00201, Proposition 3.10 and Lemma 6.5.
-/

@[expose] public section

noncomputable section

open Relation Module

namespace TopComb.GraphAsymptotics

open WordsAndSets

universe u v w t

namespace WordsAndSets

variable {W : Type u} {M : Type v} {I : Type w}

/-! ### Maps between the index sets of the multisets -/

open scoped Classical in
/-- The image of a tuple under a map of the index sets of the multisets: multisets with the same
image are added. -/
def mapSets {N : Type*} (f : M → N) (p : WordsAndSets W M I) : WordsAndSets W N I :=
  ⟨p.word, fun n => ∑ᶠ m, if f m = n then p.set m else 0⟩

theorem mapSets_addLetter_inr [Finite M] {N : Type*} (f : M → N) (m : M) (l : I)
    (p : WordsAndSets W M I) :
    mapSets f (addLetter (.inr m) l p) = addLetter (.inr (f m)) l (mapSets f p) := by
  classical
  cases nonempty_fintype M
  refine WordsAndSets.ext rfl (funext fun n => ?_)
  have h1 : ∀ m', (addLetter (.inr m) l p).set m' = (if m' = m then {l} else 0) + p.set m' :=
    fun m' => by
      by_cases h : m' = m
      · subst h
        simp [addLetter]
      · simp [addLetter, h]
  have h2 : (addLetter (.inr (f m)) l (mapSets f p)).set n =
      (if n = f m then {l} else 0) + (mapSets f p).set n := by
    by_cases h : n = f m
    · subst h
      simp [addLetter]
    · simp [addLetter, h]
  rw [h2]
  simp only [mapSets, finsum_eq_sum_of_fintype, h1]
  rw [Finset.sum_congr rfl fun m' _ => show (if f m' = n then (if m' = m then {l} else 0) + p.set m'
    else 0) = (if m' = m then (if n = f m then {l} else 0) else 0) +
      if f m' = n then p.set m' else 0
    from ?_, Finset.sum_add_distrib, Finset.sum_ite_eq']
  · simp
  · by_cases h3 : m' = m
    · subst h3
      by_cases h4 : n = f m' <;> simp [h4, Ne.symm]
    · simp [h3]

/-- Every tuple arises from a tuple without letters in the multisets by adding letters. -/
theorem induction_addLetter [Finite M] {P : WordsAndSets W M I → Prop}
    (h0 : ∀ u, P ⟨u, fun _ => 0⟩) (h : ∀ m l p, P p → P (addLetter (.inr m) l p))
    (p : WordsAndSets W M I) : P p := by
  classical
  cases nonempty_fintype M
  obtain ⟨n, hn⟩ : ∃ n, (∑ m, p.set m).card = n := ⟨_, rfl⟩
  induction n generalizing p with
  | zero =>
    have h1 : ∀ m, p.set m = 0 := fun m =>
      (Finset.sum_eq_zero_iff.1 (Multiset.card_eq_zero.1 hn)) m (Finset.mem_univ m)
    have h2 : p = ⟨p.word, fun _ => 0⟩ := WordsAndSets.ext rfl (funext h1)
    exact h2 ▸ h0 _
  | succ n ih =>
    obtain ⟨m, hm⟩ : ∃ m, p.set m ≠ 0 := by
      by_contra! h1
      simp [h1] at hn
    obtain ⟨l, hl⟩ := Multiset.exists_mem_of_ne_zero hm
    let q : WordsAndSets W M I := ⟨p.word, Function.update p.set m ((p.set m).erase l)⟩
    have h1 : addLetter (.inr m) l q = p := by
      refine WordsAndSets.ext rfl (funext fun m' => ?_)
      by_cases h2 : m' = m
      · subst h2
        simp [addLetter, q, Multiset.cons_erase hl]
      · simp [addLetter, q, h2]
    refine h1 ▸ h m l q (ih q ?_)
    have h3 : (∑ m, p.set m) = l ::ₘ ∑ m, q.set m :=
      sum_eq_cons m (by simp [q, Multiset.cons_erase hl]) fun m' h => by simp [q, h]
    rw [h3, Multiset.card_cons] at hn
    omega

theorem content_mapSets [Finite W] [Finite M] {N : Type*} [Finite N] (f : M → N)
    (p : WordsAndSets W M I) : (mapSets f p).content = p.content := by
  induction p using induction_addLetter with
  | h0 u => simp [mapSets, content]
  | h m l p ih => rw [mapSets_addLetter_inr, content_addLetter, content_addLetter, ih]

end WordsAndSets

namespace ComponentLinks

variable {W : Type u} {M : Type v} {L : Type t} {I : Type w} (A : ComponentLinks W M L)

section Part

variable [Finite W] [Finite M] {c : Multiset I}

/-- **A letter is moved along a link**, from the first end to the second end. -/
def LetterMove (c : Multiset I) (p p' : Part W M c) : Prop :=
  ∃ e z, letter (A.ends e false) z = p ∧ letter (A.ends e true) z = p'

/-- **The classes of tuples** of words and multisets with content `c`: tuples are identified if
letters are moved along links. -/
def PartClass (c : Multiset I) : Type max u v w := Quot (A.LetterMove c)

/-- The class of a tuple. -/
def partClass (p : Part W M c) : A.PartClass c := Quot.mk _ p

theorem surjective_partClass : Function.Surjective (A.partClass (c := c)) := Quot.mk_surjective

instance (c : Multiset I) : Finite (A.PartClass c) :=
  Finite.of_surjective _ A.surjective_partClass

variable {A}

theorem partClass_letter_eq (e : L) (b b' : Bool) (z : ShiftPart W M c) :
    A.partClass (letter (A.ends e b) z) = A.partClass (letter (A.ends e b') z) := by
  have : A.partClass (letter (A.ends e false) z) = A.partClass (letter (A.ends e true) z) :=
    Quot.sound ⟨e, z, rfl, rfl⟩
  cases b <;> cases b' <;> first | rfl | exact this | exact this.symm

/-! ### The gluing of a word -/

section Glue

variable {e : L} {b : Bool} {i : W} {σ : Bool} {y : ComponentEnd {w // w ≠ i} M}
  (h : A.ends e b = .inl (i, σ)) (h' : A.ends e (!b) = y.incl i)
include h h'

theorem partClass_eq_of_joinPart_eq {p p' : Part W M c} (hp : joinPart σ y p = joinPart σ y p') :
    A.partClass p = A.partClass p' := by
  induction (joinPart_eq_iff y p p').1 hp with
  | rel p p' hz =>
    obtain ⟨z, rfl, rfl⟩ := hz
    rw [← h, ← h', partClass_letter_eq]
  | refl => rfl
  | symm _ _ hz ih => exact (ih ((joinPart_eq_iff y _ _).2 hz)).symm
  | trans _ _ _ hz hz' ih ih' =>
    exact (ih ((joinPart_eq_iff y _ _).2 hz)).trans (ih' ((joinPart_eq_iff y _ _).2 hz'))

/-- The gluing of a word does not change the classes of tuples. -/
def glueClassEquiv (c : Multiset I) : A.PartClass c ≃ (A.glue h h').PartClass c := by
  have key : ∀ (e' : {e' // e' ≠ e}) (b' : Bool) (z : ShiftPart W M c),
      joinPart σ y (letter (A.ends e' b') z) =
        letter ((A.glue h h').ends e' b') (joinShiftPart σ y z) :=
    fun e' b' z => joinPart_letter y (ends_ne h h' e' b').1 (ends_ne h h' e' b').2 z
  refine .ofBijective (Quot.lift (fun p => (A.glue h h').partClass (joinPart σ y p)) ?_) ⟨?_, ?_⟩
  · rintro _ _ ⟨e', z, rfl, rfl⟩
    by_cases he : e' = e
    · subst he
      have h1 : ∀ d,
          joinPart σ y (letter (A.ends e' d) z) = joinPart σ y (letter (y.incl i) z) := by
        intro d
        by_cases hd : d = b
        · rw [hd, h, joinPart_letter_eq]
        · rw [Bool.eq_not_of_ne hd, h']
      rw [h1, h1]
    · rw [key ⟨e', he⟩, key ⟨e', he⟩, partClass_letter_eq]
  · have h1 : ∀ q q' : Part {w // w ≠ i} M c, EqvGen ((A.glue h h').LetterMove c) q q' →
        ∀ p p', joinPart σ y p = q → joinPart σ y p' = q' → A.partClass p = A.partClass p' := by
      intro q q' hq
      induction hq with
      | rel q q' hq =>
        obtain ⟨e', z, rfl, rfl⟩ := hq
        obtain ⟨z, rfl⟩ := surjective_joinShiftPart (σ := σ) y z
        intro p p' hp hp'
        rw [← key] at hp hp'
        rw [partClass_eq_of_joinPart_eq h h' hp, partClass_eq_of_joinPart_eq h h' hp',
          partClass_letter_eq]
      | refl q => exact fun p p' hp hp' => partClass_eq_of_joinPart_eq h h' (hp.trans hp'.symm)
      | symm _ _ _ ih => exact fun p p' hp hp' => (ih p' p hp' hp).symm
      | trans _ q _ _ _ ih ih' =>
        intro p p' hp hp'
        obtain ⟨p'', hp''⟩ := surjective_joinPart (σ := σ) y q
        exact (ih p p'' hp hp'').trans (ih' p'' p' hp'' hp')
    rintro ⟨p⟩ ⟨p'⟩ hp
    exact h1 _ _ (Quot.eqvGen_exact hp) p p' rfl rfl
  · rintro ⟨q⟩
    obtain ⟨p, rfl⟩ := surjective_joinPart (σ := σ) y q
    exact ⟨A.partClass p, rfl⟩

end Glue

/-! ### The case without links at words -/

section Collapse

variable (A) in
/-- The class of the component with the multiset at `m`. -/
def setClass (m : M) : {q // A.IsEssential q} := ⟨A.classOf (.inr m), m, rfl⟩

omit [Finite W] [Finite M] in
theorem surjective_setClass : Function.Surjective A.setClass := fun ⟨_, m, hm⟩ =>
  ⟨m, Subtype.ext hm⟩

instance : Finite {q // A.IsEssential q} := .of_surjective _ (surjective_setClass (A := A))

variable (A) in
/-- A letter is moved along a link, for tuples of arbitrary content. -/
def AnyMove (p p' : WordsAndSets W M I) : Prop :=
  ∃ e l q, addLetter (A.ends e false) l q = p ∧ addLetter (A.ends e true) l q = p'

theorem partClass_eq_of_anyMove {p p' : WordsAndSets W M I} (h : EqvGen A.AnyMove p p') :
    ∃ hc : p.content = p'.content, ∀ (hp : p.content = c),
      A.partClass ⟨p, hp⟩ = A.partClass ⟨p', hc.symm.trans hp⟩ := by
  induction h with
  | rel p p' h =>
    obtain ⟨e, l, q, rfl, rfl⟩ := h
    refine ⟨by rw [content_addLetter, content_addLetter], fun hp => ?_⟩
    exact Quot.sound ⟨e, ⟨l, q, (content_addLetter _ _ _).symm.trans hp⟩, rfl, rfl⟩
  | refl => exact ⟨rfl, fun _ => rfl⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm, fun hp => (ih.2 (ih.1.trans hp)).symm⟩
  | trans _ _ _ _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, fun hp => (ih.2 hp).trans (ih'.2 (ih.1.symm.trans hp))⟩

omit [Finite W] [Finite M] in
/-- If all links lead from a multiset to a multiset, then each letter can be moved to every multiset
of the same class. -/
theorem anyMove_of_classOf_eq (hA : ∀ e b, ∃ m, A.ends e b = .inr m) {m m' : M}
    (h : A.classOf (.inr m) = A.classOf (.inr m')) (l : I) (p : WordsAndSets W M I) :
    EqvGen A.AnyMove (addLetter (.inr m) l p) (addLetter (.inr m') l p) := by
  have key : ∀ k k', EqvGen A.Rel k k' →
      (k = k' ∨ ∃ n n', k = .inr n ∧ k' = .inr n' ∧
        EqvGen A.AnyMove (addLetter (.inr n) l p) (addLetter (.inr n') l p)) := by
    intro k k' hk
    induction hk with
    | rel k k' hk =>
      obtain ⟨e, rfl, rfl⟩ := hk
      obtain ⟨n, hn⟩ := hA e false
      obtain ⟨n', hn'⟩ := hA e true
      exact Or.inr ⟨n, n', by rw [hn]; rfl, by rw [hn']; rfl,
        .rel _ _ ⟨e, l, p, by rw [hn], by rw [hn']⟩⟩
    | refl => exact Or.inl rfl
    | symm _ _ _ ih =>
      rcases ih with rfl | ⟨n, n', h1, h2, h3⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨n', n, h2, h1, h3.symm⟩
    | trans _ _ _ _ _ ih ih' =>
      rcases ih with rfl | ⟨n, n', rfl, rfl, h3⟩
      · exact ih'
      rcases ih' with rfl | ⟨n₁, n₂, h4, rfl, h6⟩
      · exact Or.inr ⟨n, n', rfl, rfl, h3⟩
      · obtain rfl := Sum.inr_injective h4
        exact Or.inr ⟨n, n₂, rfl, rfl, h3.trans _ _ _ h6⟩
  rcases key _ _ (Quot.eqvGen_exact h) with h1 | ⟨n, n', h1, h2, h3⟩
  · rw [Sum.inr_injective h1]
    exact .refl _
  · rwa [Sum.inr_injective h1, Sum.inr_injective h2]

omit [Finite W] [Finite M] in
theorem anyMove_addLetter (hA : ∀ e b, ∃ m, A.ends e b = .inr m) (m : M) (l : I)
    {p p' : WordsAndSets W M I} (h : EqvGen A.AnyMove p p') :
    EqvGen A.AnyMove (addLetter (.inr m) l p) (addLetter (.inr m) l p') := by
  induction h with
  | rel p p' h =>
    obtain ⟨e, l', q, rfl, rfl⟩ := h
    exact .rel _ _ ⟨e, l', addLetter (.inr m) l q, addLetter_comm (fun _ => hA e _) _ _ _,
      addLetter_comm (fun _ => hA e _) _ _ _⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- If all links lead from a multiset to a multiset, then the classes of tuples are the tuples in
which the multisets of the same class are added. -/
theorem card_partClass_of_ends_eq_inr (hA : ∀ e b, ∃ m, A.ends e b = .inr m) :
    Nat.card (A.PartClass c) = Nat.card (Part W {q // A.IsEssential q} c) := by
  let s := Function.surjInv (surjective_setClass (A := A))
  have hs : ∀ q, A.setClass (s q) = q := Function.surjInv_eq _
  have h1 : ∀ p : WordsAndSets W M I, EqvGen A.AnyMove p (mapSets s (mapSets A.setClass p)) := by
    intro p
    induction p using induction_addLetter with
    | h0 u =>
      have : mapSets s (mapSets A.setClass (⟨u, fun _ => 0⟩ : WordsAndSets W M I)) =
          ⟨u, fun _ => 0⟩ := by simp [mapSets]
      rw [this]
      exact .refl _
    | h m l p ih =>
      rw [mapSets_addLetter_inr, mapSets_addLetter_inr]
      refine (anyMove_of_classOf_eq hA ?_ l p).trans _ _ _ (anyMove_addLetter hA _ l ih)
      exact (congrArg Subtype.val (hs (A.setClass m))).symm
  have h2 : ∀ q : WordsAndSets W {q // A.IsEssential q} I,
      mapSets A.setClass (mapSets s q) = q := by
    intro q
    induction q using induction_addLetter with
    | h0 u => simp [mapSets]
    | h m l p ih => rw [mapSets_addLetter_inr, mapSets_addLetter_inr, ih, hs]
  refine Nat.card_congr
    { toFun := Quot.lift (fun p => ⟨mapSets A.setClass p.1, (content_mapSets _ _).trans p.2⟩) ?_
      invFun := fun q => A.partClass ⟨mapSets s q.1, (content_mapSets _ _).trans q.2⟩
      left_inv := ?_
      right_inv := fun q => Subtype.ext (h2 q.1) }
  · rintro _ _ ⟨e, z, rfl, rfl⟩
    refine Subtype.ext ?_
    obtain ⟨m, hm⟩ := hA e false
    obtain ⟨m', hm'⟩ := hA e true
    change mapSets _ (addLetter _ _ _) = mapSets _ (addLetter _ _ _)
    rw [hm, hm', mapSets_addLetter_inr, mapSets_addLetter_inr]
    have h3 : A.setClass m = A.setClass m' :=
      Subtype.ext (Quot.sound ⟨e, by rw [hm]; rfl, by rw [hm']; rfl⟩)
    rw [h3]
  · rintro ⟨p⟩
    obtain ⟨_, h3⟩ := partClass_eq_of_anyMove (c := c) (h1 p.1)
    exact (h3 p.2).symm

end Collapse

/-! ### The number of classes -/

/-- **The number of classes of tuples.** If no class of linked components is a circle, then the
number of classes of tuples whose content is a set with `k` elements is `mapWordCount m n k`, where
`m` is the number of classes of linked components with a multiset, and `n` is the number of the
other classes. -/
theorem card_partClass (hA : A.IsOpen) (c : Finset I) :
    Nat.card (A.PartClass c.val) = mapWordCount A.numSets A.numWords c.card := by
  revert hA
  refine glueInduction (motive := fun W L _ A => A.IsOpen →
    Nat.card (A.PartClass c.val) = mapWordCount A.numSets A.numWords c.card) ?_ ?_ A
  · intro W L _ A h hA
    rw [card_partClass_of_ends_eq_inr (h.exists_ends_eq_inr hA), card_part, h.numWords_eq]
    rfl
  · intro W L _ A e b i σ y h h' ih hA
    rw [Nat.card_congr (glueClassEquiv h h' c.val), ih (hA.glue h h'), numSets_glue, numWords_glue]

/-! ### The cokernel of the differences of the ends -/

variable (A) (R : Type*) [CommRing R]

/-- The submodule that is generated by the differences of the actions of the two ends of the
links. -/
def letterSubRange (c : Multiset I) : Submodule R (Part W M c →₀ R) :=
  ⨆ e, LinearMap.range (letterSub R c (A.ends e false) (A.ends e true))

/-- The kernel of the linear map to the free module on the classes of tuples is generated by the
differences of the actions of the two ends of the links. -/
theorem ker_lmapDomain_partClass (c : Multiset I) :
    LinearMap.ker (Finsupp.lmapDomain R R (A.partClass (c := c))) = A.letterSubRange R c := by
  have h1 := exact_lmapDomain_sub R
    (a := fun z : L × ShiftPart W M c => letter (A.ends z.1 false) z.2)
    (b := fun z => letter (A.ends z.1 true) z.2) (q := A.partClass (c := c))
    (fun z => partClass_letter_eq _ _ _ _) fun p p' h =>
      (Quot.eqvGen_exact h).mono fun p p' ⟨e, z, h⟩ => ⟨(e, z), h⟩
  rw [LinearMap.exact_iff] at h1
  rw [h1, letterSubRange]
  refine le_antisymm ?_ (iSup_le fun e => ?_)
  · rintro _ ⟨x, rfl⟩
    induction x using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact zero_mem _
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | single z r =>
      refine Submodule.mem_iSup_of_mem z.1 ⟨Finsupp.single z.2 r, ?_⟩
      rw [letterSub_single]
      simp
  · rintro _ ⟨x, rfl⟩
    refine ⟨Finsupp.lmapDomain R R (Prod.mk e) x, ?_⟩
    simp only [letterSub, LinearMap.sub_apply, Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
    rfl

/-- The cokernel of the differences of the actions of the two ends of the links is the free module
on the classes of tuples. -/
def quotientLetterSubEquiv (c : Multiset I) :
    ((Part W M c →₀ R) ⧸ A.letterSubRange R c) ≃ₗ[R] (A.PartClass c →₀ R) :=
  (Submodule.quotEquivOfEq _ _ (A.ker_lmapDomain_partClass R c).symm).trans
    (LinearMap.quotKerEquivOfSurjective _ (Finsupp.mapDomain_surjective A.surjective_partClass))

/-- **The dimension of the cokernel** of the differences of the actions of the two ends of the
links: if no class of linked components is a circle, then the dimension for a set with `k` elements
is `mapWordCount m n k`, where `m` is the number of classes of linked components with a multiset,
and `n` is the number of the other classes. In arXiv:2510.00201, Lemma
6.5 and Proposition 3.10 describe the module `H_0` in this way. -/
theorem finrank_quotient_letterSub [Nontrivial R] (hA : A.IsOpen) (c : Finset I) :
    finrank R ((Part W M c.val →₀ R) ⧸ A.letterSubRange R c.val) =
      mapWordCount A.numSets A.numWords c.card := by
  rw [(A.quotientLetterSubEquiv R c.val).finrank_eq, ← card_partClass hA]
  cases nonempty_fintype (A.PartClass c.val)
  rw [finrank_finsupp_self, Nat.card_eq_fintype_card]

end Part

end ComponentLinks

end TopComb.GraphAsymptotics
