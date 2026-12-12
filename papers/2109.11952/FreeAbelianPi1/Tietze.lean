module

public import FreeAbelianPi1.Critical
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Removing generators of a 3-presentation (Lemmas 3.8–3.10)

Lemmas 3.8, 3.9 and 3.10 of arXiv:2109.11952 (F. Frick, M. Superdock), for a 3-presentation
`φ : ⟨S | R⟩ ≅ ℤⁿ`.

* `lemma_3_8`: if a generator `g` is trivial in `⟨S | R⟩`, removing it from `S` and from every
  relation (`Word3.dropGen`) gives a 3-presentation `⟨S ∖ {g} | R'⟩ ≅ ℤⁿ`.
* `lemma_3_9`: if `g^a h^b` is trivial in `⟨S | R⟩`, with `g ≠ h` and `a, b` relatively prime,
  replacing `g` by `i^b` and `h` by `i^{-a}` in every relation, for a fresh generator `i`
  (`Word3.mergeGen`), gives a 3-presentation `⟨S ∖ {g, h} ∪ {i} | R'⟩ ≅ ℤⁿ`. The fresh generator
  is `none : Option {x // x ≠ g ∧ x ≠ h}`.
* `lemma_3_10`: if `|S|` is minimal, every relation whose normal form is not the empty word is
  conjugate to `g^a h^b i^c` with distinct `g, h, i` and nonzero `a, b, c`, and has dimension two.

The isomorphisms of presented groups are built from maps between the generators in both
directions that are inverse to each other on generators (`presEquiv`), in place of a sequence of
Tietze transformations (Remark 3.7).
-/

@[expose] public section

namespace FreeAbelianPi1

/-! ### Isomorphisms of presented groups -/

section General

variable {α β : Type*}

/-- An isomorphism of presented groups, from maps between the generators in both directions that
kill the relators and are inverse to each other on generators. -/
noncomputable def presEquiv {R₁ : Set (FreeGroup α)} {R₂ : Set (FreeGroup β)}
    (f : α → PresentedGroup R₂) (g : β → PresentedGroup R₁)
    (hf : ∀ r ∈ R₁, FreeGroup.lift f r = 1) (hg : ∀ r ∈ R₂, FreeGroup.lift g r = 1)
    (hgf : ∀ a, PresentedGroup.toGroup hg (f a) = PresentedGroup.of a)
    (hfg : ∀ b, PresentedGroup.toGroup hf (g b) = PresentedGroup.of b) :
    PresentedGroup R₁ ≃* PresentedGroup R₂ :=
  MonoidHom.toMulEquiv (PresentedGroup.toGroup hf) (PresentedGroup.toGroup hg)
    (PresentedGroup.ext fun a => by simp [PresentedGroup.toGroup.of, hgf])
    (PresentedGroup.ext fun b => by simp [PresentedGroup.toGroup.of, hfg])

theorem presEquiv_symm_of {R₁ : Set (FreeGroup α)} {R₂ : Set (FreeGroup β)}
    (f : α → PresentedGroup R₂) (g : β → PresentedGroup R₁)
    (hf : ∀ r ∈ R₁, FreeGroup.lift f r = 1) (hg : ∀ r ∈ R₂, FreeGroup.lift g r = 1)
    (hgf : ∀ a, PresentedGroup.toGroup hg (f a) = PresentedGroup.of a)
    (hfg : ∀ b, PresentedGroup.toGroup hf (g b) = PresentedGroup.of b) (b : β) :
    (presEquiv f g hf hg hgf hfg).symm (PresentedGroup.of b) = g b :=
  PresentedGroup.toGroup.of hg

theorem lift_sylProd {G : Type*} [Group G] (f : α → G) (l : List (α × ℤ)) :
    FreeGroup.lift f (sylProd l) = (l.map fun p => f p.1 ^ p.2).prod := by
  induction l with
  | nil => simp
  | cons p l ih => simp [ih]

/-- The relators `R ⊆ F(S)` of a finite set of words. -/
abbrev relSet (R : Finset (Word3 α)) : Set (FreeGroup α) :=
  Word3.toFreeGroup '' (R : Set (Word3 α))

theorem lift_of_eq_mk (R : Set (FreeGroup α)) :
    FreeGroup.lift (PresentedGroup.of (rels := R)) = PresentedGroup.mk R :=
  FreeGroup.ext_hom _ _ fun _ => rfl

/-- A relator is trivial in the presented group. -/
theorem lift_of_relator {R : Finset (Word3 α)} {w : Word3 α} (hw : w ∈ R) :
    FreeGroup.lift (PresentedGroup.of (rels := relSet R)) w.toFreeGroup = 1 := by
  rw [lift_of_eq_mk]
  exact PresentedGroup.one_of_mem ⟨w, hw, rfl⟩

end General

/-! ### The rewritten relations -/

namespace Word3

variable {α : Type*} [DecidableEq α]

/-- A syllable `(x, e)` with `x ≠ g`, restricted to `{x // x ≠ g}`; syllables of `g` are
dropped. -/
def dropSyl (g : α) (p : α × ℤ) : Option ({x // x ≠ g} × ℤ) :=
  if h : p.1 = g then none else some (⟨p.1, h⟩, p.2)

/-- Lemma 3.8: the word `r` with every syllable of the generator `g` removed. -/
def dropGen (g : α) (r : Word3 α) : Word3 {x // x ≠ g} :=
  ⟨r.syl.filterMap (dropSyl g), (List.length_filterMap_le _ _).trans r.len_le⟩

theorem prod_filterMap_dropSyl {G : Type*} [Group G] (g : α) (f : {x // x ≠ g} → G)
    (l : List (α × ℤ)) :
    ((l.filterMap (dropSyl g)).map fun p => f p.1 ^ p.2).prod =
      (l.map fun p => (if h : p.1 = g then 1 else f ⟨p.1, h⟩) ^ p.2).prod := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    by_cases h : p.1 = g
    · have : dropSyl g p = none := by simp [dropSyl, h]
      simp only [List.filterMap_cons, this, List.map_cons, List.prod_cons, ih]
      simp [h]
    · have : dropSyl g p = some (⟨p.1, h⟩, p.2) := by simp [dropSyl, h]
      simp only [List.filterMap_cons, this, List.map_cons, List.prod_cons, ih]
      simp [h]

theorem lift_dropGen {G : Type*} [Group G] (g : α) (f : {x // x ≠ g} → G) (r : Word3 α) :
    FreeGroup.lift f (r.dropGen g).toFreeGroup =
      FreeGroup.lift (fun x => if h : x = g then 1 else f ⟨x, h⟩) r.toFreeGroup := by
  simp only [dropGen, toFreeGroup, lift_sylProd]
  exact prod_filterMap_dropSyl g f r.syl

/-- A syllable with `g^e` replaced by `i^{be}` and `h^e` by `i^{-ae}`, where the fresh generator
`i` is `none`. -/
def mergeSyl (g h : α) (a b : ℤ) (p : α × ℤ) : Option {x // x ≠ g ∧ x ≠ h} × ℤ :=
  if hg : p.1 = g then (none, b * p.2)
  else if hh : p.1 = h then (none, -a * p.2) else (some ⟨p.1, hg, hh⟩, p.2)

/-- Lemma 3.9: the word `r` with `g` replaced by `i^b` and `h` by `i^{-a}`, where the fresh
generator `i` is `none`. -/
def mergeGen (g h : α) (a b : ℤ) (r : Word3 α) : Word3 (Option {x // x ≠ g ∧ x ≠ h}) :=
  ⟨r.syl.map (mergeSyl g h a b), by simpa using r.len_le⟩

theorem lift_mergeGen {G : Type*} [Group G] (g h : α) (a b : ℤ)
    (f : Option {x // x ≠ g ∧ x ≠ h} → G) (r : Word3 α) :
    FreeGroup.lift f (r.mergeGen g h a b).toFreeGroup =
      FreeGroup.lift (fun x => if hg : x = g then f none ^ b
        else if hh : x = h then f none ^ (-a) else f (some ⟨x, hg, hh⟩)) r.toFreeGroup := by
  obtain ⟨l, -⟩ := r
  simp only [mergeGen, toFreeGroup, lift_sylProd, List.map_map]
  congr 1
  refine List.map_congr_left fun ⟨x, e⟩ _ => ?_
  by_cases hg : x = g
  · subst hg
    simp [mergeSyl, zpow_mul]
  · by_cases hh : x = h
    · subst hh
      simp [mergeSyl, hg, zpow_mul]
    · simp [mergeSyl, hg, hh]

end Word3

/-! ### Lemmas 3.8 and 3.9 for presented groups -/

section Presented

variable {S : Type*} [DecidableEq S] {R : Finset (Word3 S)}

/-- Lemma 3.8 for an arbitrary group `G`. -/
theorem exists_dropGen_equiv {G : Type*} [Group G] (φ : PresentedGroup (relSet R) ≃* G) (g : S)
    (hg : (PresentedGroup.of g : PresentedGroup (relSet R)) = 1) :
    ∃ ψ : PresentedGroup (relSet (R.image (Word3.dropGen g))) ≃* G,
      ∀ x : {x // x ≠ g}, ψ (PresentedGroup.of x) = φ (PresentedGroup.of x.1) := by
  classical
  let f : S → PresentedGroup (relSet (R.image (Word3.dropGen g))) := fun x =>
    if h : x = g then 1 else PresentedGroup.of ⟨x, h⟩
  let f' : {x // x ≠ g} → PresentedGroup (relSet R) := fun x => PresentedGroup.of x.1
  have hf : ∀ r ∈ relSet R, FreeGroup.lift f r = 1 := by
    rintro _ ⟨w, hw, rfl⟩
    have := Word3.lift_dropGen g
      (PresentedGroup.of (rels := relSet (R.image (Word3.dropGen g)))) w
    rw [lift_of_relator (Finset.mem_image_of_mem _ hw)] at this
    exact this.symm
  have hf' : ∀ r ∈ relSet (R.image (Word3.dropGen g)), FreeGroup.lift f' r = 1 := by
    rintro _ ⟨w', hw', rfl⟩
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hw'
    rw [Word3.lift_dropGen]
    have : (fun x => if h : x = g then (1 : PresentedGroup (relSet R)) else f' ⟨x, h⟩) =
        PresentedGroup.of := by
      funext x
      by_cases h : x = g
      · subst h; simp [hg]
      · simp [h, f']
    rw [this]
    exact lift_of_relator hw
  have hgf : ∀ x, PresentedGroup.toGroup hf' (f x) = PresentedGroup.of x := by
    intro x
    by_cases h : x = g
    · subst h; simp [f, hg]
    · simp [f, h, PresentedGroup.toGroup.of, f']
  have hfg : ∀ x, PresentedGroup.toGroup hf (f' x) = PresentedGroup.of x := by
    intro x
    simp [f', PresentedGroup.toGroup.of, f, x.2]
  refine ⟨(presEquiv f f' hf hf' hgf hfg).symm.trans φ, fun x => ?_⟩
  simp [presEquiv_symm_of, f']

/-- Lemma 3.9 for a presentation of `ℤⁿ`. -/
theorem exists_mergeGen_equiv {n : ℕ} (φ : PresentedGroup (relSet R) ≃* Multiplicative (Fin n → ℤ))
    {g h : S} (hgh : g ≠ h) {a b : ℤ} (hab : Int.gcd a b = 1)
    (hrel : (PresentedGroup.of g ^ a * PresentedGroup.of h ^ b : PresentedGroup (relSet R)) = 1) :
    ∃ ψ : PresentedGroup (relSet (R.image (Word3.mergeGen g h a b))) ≃*
        Multiplicative (Fin n → ℤ),
      (∀ x : {x // x ≠ g ∧ x ≠ h}, ψ (PresentedGroup.of (some x)) = φ (PresentedGroup.of x.1)) ∧
      ψ (PresentedGroup.of none) ^ b = φ (PresentedGroup.of g) ∧
      ψ (PresentedGroup.of none) ^ (-a) = φ (PresentedGroup.of h) := by
  classical
  set c := Int.gcdA a b
  set d := Int.gcdB a b
  have hcd : a * c + b * d = 1 := by
    have := Int.gcd_eq_gcd_ab a b
    rw [hab] at this
    exact_mod_cast this.symm
  -- the coordinates of `φ(g)` and `φ(h)`
  set u := Multiplicative.toAdd (φ (PresentedGroup.of g))
  set v := Multiplicative.toAdd (φ (PresentedGroup.of h))
  have huv : ∀ k, a * u k + b * v k = 0 := by
    intro k
    have := congrArg (fun y => Multiplicative.toAdd (φ y) k) hrel
    simpa [u, v] using this
  let i₀ : PresentedGroup (relSet R) := PresentedGroup.of g ^ d * PresentedGroup.of h ^ (-c)
  have hib : i₀ ^ b = PresentedGroup.of g := by
    apply φ.injective
    apply Multiplicative.toAdd.injective
    funext k
    simp only [i₀, map_zpow, map_mul, toAdd_zpow, toAdd_mul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    linear_combination (-c) * huv k + u k * hcd
  have hia : i₀ ^ (-a) = PresentedGroup.of h := by
    apply φ.injective
    apply Multiplicative.toAdd.injective
    funext k
    simp only [i₀, map_zpow, map_mul, toAdd_zpow, toAdd_mul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    linear_combination (-d) * huv k + v k * hcd
  let R' := R.image (Word3.mergeGen g h a b)
  let f : S → PresentedGroup (relSet R') := fun x =>
    if hg : x = g then PresentedGroup.of none ^ b
    else if hh : x = h then PresentedGroup.of none ^ (-a) else PresentedGroup.of (some ⟨x, hg, hh⟩)
  let f' : Option {x // x ≠ g ∧ x ≠ h} → PresentedGroup (relSet R) := fun y =>
    y.elim i₀ fun x => PresentedGroup.of x.1
  have hf : ∀ r ∈ relSet R, FreeGroup.lift f r = 1 := by
    rintro _ ⟨w, hw, rfl⟩
    have := Word3.lift_mergeGen g h a b (PresentedGroup.of (rels := relSet R')) w
    rw [lift_of_relator (Finset.mem_image_of_mem _ hw)] at this
    exact this.symm
  have hf' : ∀ r ∈ relSet R', FreeGroup.lift f' r = 1 := by
    rintro _ ⟨w', hw', rfl⟩
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hw'
    rw [Word3.lift_mergeGen]
    have : (fun x => if hg : x = g then f' none ^ b
        else if hh : x = h then f' none ^ (-a) else f' (some ⟨x, hg, hh⟩)) =
        PresentedGroup.of := by
      funext x
      by_cases hg : x = g
      · subst hg; simpa [f'] using hib
      · by_cases hh : x = h
        · subst hh; simpa [f', hg] using hia
        · simp [f', hg, hh]
    rw [this]
    exact lift_of_relator hw
  have hgf : ∀ x, PresentedGroup.toGroup hf' (f x) = PresentedGroup.of x := by
    intro x
    by_cases hg : x = g
    · subst hg; simpa [f, PresentedGroup.toGroup.of, f'] using hib
    · by_cases hh : x = h
      · subst hh; simpa [f, hg, PresentedGroup.toGroup.of, f'] using hia
      · simp [f, hg, hh, PresentedGroup.toGroup.of, f']
  have hfg : ∀ y, PresentedGroup.toGroup hf (f' y) = PresentedGroup.of y := by
    rintro (_ | x)
    · have hfg' : f g = PresentedGroup.of none ^ b := by simp [f]
      have hfh : f h = PresentedGroup.of none ^ (-a) := by simp [f, Ne.symm hgh]
      show PresentedGroup.toGroup hf i₀ = _
      simp only [i₀, map_mul, map_zpow, PresentedGroup.toGroup.of]
      rw [hfg', hfh, ← zpow_mul, ← zpow_mul, ← zpow_add,
        show b * d + -a * -c = 1 by linear_combination hcd, zpow_one]
    · simp [f', PresentedGroup.toGroup.of, f, x.2.1, x.2.2]
  refine ⟨(presEquiv f f' hf hf' hgf hfg).symm.trans φ, fun x => ?_, ?_, ?_⟩
  · simp [presEquiv_symm_of, f']
  · simp only [MulEquiv.trans_apply, presEquiv_symm_of, f', Option.elim, ← map_zpow, hib]
  · simp only [MulEquiv.trans_apply, presEquiv_symm_of, f', Option.elim, ← map_zpow, hia]

end Presented

/-! ### Lemmas 3.8–3.10 for 3-presentations of `ℤⁿ` -/

namespace ThreePres

variable {n : ℕ} (P : ThreePres (Multiplicative (Fin n → ℤ)))

/-- **Lemma 3.8 of arXiv:2109.11952.** If the generator `g` is trivial in `⟨S | R⟩`, then
removing `g` from `S` and from every relation gives a 3-presentation
`⟨S ∖ {g} | R'⟩ ≅ ℤⁿ`, which agrees with `φ` on the remaining generators. -/
theorem lemma_3_8 (g : P.S)
    (hg : (PresentedGroup.of g : PresentedGroup (relSet P.R)) = 1) :
    ∃ ψ : PresentedGroup (relSet (P.R.image (Word3.dropGen g))) ≃* Multiplicative (Fin n → ℤ),
      ∀ x : {x // x ≠ g}, ψ (PresentedGroup.of x) = P.φ (PresentedGroup.of x.1) :=
  exists_dropGen_equiv P.φ g hg

/-- **Lemma 3.9 of arXiv:2109.11952.** If `g^a h^b` is trivial in `⟨S | R⟩`, where `g ≠ h` and
`a, b` are relatively prime, then replacing `g` by `i^b` and `h` by `i^{-a}` in every relation,
for a fresh generator `i = none`, gives a 3-presentation `⟨S ∖ {g, h} ∪ {i} | R'⟩ ≅ ℤⁿ`, which
agrees with `φ` on the remaining generators and sends `i^b` to `φ(g)` and `i^{-a}` to `φ(h)`. -/
theorem lemma_3_9 {g h : P.S} (hgh : g ≠ h) {a b : ℤ} (hab : Int.gcd a b = 1)
    (hrel : (PresentedGroup.of g ^ a * PresentedGroup.of h ^ b : PresentedGroup (relSet P.R)) = 1) :
    ∃ ψ : PresentedGroup (relSet (P.R.image (Word3.mergeGen g h a b))) ≃*
        Multiplicative (Fin n → ℤ),
      (∀ x : {x // x ≠ g ∧ x ≠ h}, ψ (PresentedGroup.of (some x)) = P.φ (PresentedGroup.of x.1)) ∧
      ψ (PresentedGroup.of none) ^ b = P.φ (PresentedGroup.of g) ∧
      ψ (PresentedGroup.of none) ^ (-a) = P.φ (PresentedGroup.of h) :=
  exists_mergeGen_equiv P.φ hgh hab hrel

/-- The vector `φ(g) ∈ ℤⁿ` of a generator. -/
def ivec (g : P.S) : Fin n → ℤ := Multiplicative.toAdd (P.φ (PresentedGroup.of g))

theorem vec_apply (g : P.S) (k : Fin n) : P.vec g k = (P.ivec g k : ℝ) := rfl

/-- An element of `⟨S | R⟩` is trivial if and only if the coordinates of its image vanish. -/
theorem eq_one_iff (x : PresentedGroup (relSet P.R)) :
    x = 1 ↔ ∀ k, Multiplicative.toAdd (P.φ x) k = 0 := by
  constructor
  · rintro rfl k; simp
  · intro h
    apply P.φ.injective
    apply Multiplicative.toAdd.injective
    funext k
    simpa using h k

theorem mk_of (x : P.S) :
    PresentedGroup.mk (relSet P.R) (FreeGroup.of x) = PresentedGroup.of x := rfl

/-- The coordinates of the image of a product of syllables. -/
theorem coord_sylProd (l : List (P.S × ℤ)) (k : Fin n) :
    Multiplicative.toAdd (P.φ (PresentedGroup.mk (relSet P.R) (sylProd l))) k =
      (l.map fun p => p.2 * P.ivec p.1 k).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [sylProd_cons, map_mul, map_mul, toAdd_mul, Pi.add_apply, ih, map_zpow, mk_of, map_zpow,
      toAdd_zpow, List.map_cons, List.sum_cons]
    rfl

variable {P}

/-- Under minimality, no generator is trivial (Lemma 3.8). -/
theorem ivec_ne_zero (hmin : ∀ Q : ThreePres (Multiplicative (Fin n → ℤ)),
    Fintype.card P.S ≤ Fintype.card Q.S) (x : P.S) : P.ivec x ≠ 0 := by
  intro h0
  have hx : (PresentedGroup.of x : PresentedGroup (relSet P.R)) = 1 :=
    (P.eq_one_iff _).mpr fun k => by simpa [ivec] using congrFun h0 k
  obtain ⟨ψ, -⟩ := P.lemma_3_8 x hx
  have := hmin ⟨{y // y ≠ x}, P.R.image (Word3.dropGen x), ψ⟩
  exact absurd this (not_le.mpr (Fintype.card_subtype_lt (x := x) (by simp)))

/-- Under minimality, no two distinct generators satisfy `a φ(x) + b φ(y) = 0` with `a ≠ 0`
(Lemma 3.9). -/
theorem not_rel (hmin : ∀ Q : ThreePres (Multiplicative (Fin n → ℤ)),
    Fintype.card P.S ≤ Fintype.card Q.S) {x y : P.S} (hxy : x ≠ y) {a b : ℤ} (ha : a ≠ 0)
    (hrel : ∀ k, a * P.ivec x k + b * P.ivec y k = 0) : False := by
  classical
  have hpos : 0 < Int.gcd a b := Int.gcd_pos_of_ne_zero_left b ha
  obtain ⟨m, a', b', hm, hab', rfl, rfl⟩ := Int.exists_gcd_one' hpos
  have hrel' : ∀ k, a' * P.ivec x k + b' * P.ivec y k = 0 := by
    intro k
    have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
    have := hrel k
    have : (m : ℤ) * (a' * P.ivec x k + b' * P.ivec y k) = 0 := by linear_combination this
    exact (mul_eq_zero.mp this).resolve_left hm'
  have hone : (PresentedGroup.of x ^ a' * PresentedGroup.of y ^ b' :
      PresentedGroup (relSet P.R)) = 1 :=
    (P.eq_one_iff _).mpr fun k => by simpa [ivec] using hrel' k
  obtain ⟨ψ, -⟩ := P.lemma_3_9 hxy hab' hone
  have := hmin ⟨Option {z // z ≠ x ∧ z ≠ y}, P.R.image (Word3.mergeGen x y a' b'), ψ⟩
  -- `|S ∖ {x, y} ∪ {i}| = |S| − 1`
  have hcard : Fintype.card (Option {z // z ≠ x ∧ z ≠ y}) < Fintype.card P.S := by
    rw [Fintype.card_option, Fintype.card_subtype]
    have hdisj : Disjoint (Finset.univ.filter fun z : P.S => z ≠ x ∧ z ≠ y) {x, y} := by
      rw [Finset.disjoint_left]
      intro z hz hz'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      rcases Finset.mem_insert.mp hz' with rfl | hz'
      · exact hz.1 rfl
      · exact hz.2 (Finset.mem_singleton.mp hz')
    have := Finset.card_le_univ ((Finset.univ.filter fun z : P.S => z ≠ x ∧ z ≠ y) ∪ {x, y})
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hxy] at this
    omega
  exact absurd this (not_le.mpr hcard)

/-- Under minimality, the vectors of two distinct generators are not collinear. -/
theorem smul_vec_ne (hmin : ∀ Q : ThreePres (Multiplicative (Fin n → ℤ)),
    Fintype.card P.S ≤ Fintype.card Q.S) {x y : P.S} (hxy : x ≠ y) (c : ℝ) :
    c • P.vec x ≠ P.vec y := by
  intro hc
  obtain ⟨j, hj⟩ : ∃ j, P.ivec x j ≠ 0 := by
    by_contra h
    push Not at h
    exact ivec_ne_zero hmin x (funext h)
  -- `φ(x)_j φ(y) − φ(y)_j φ(x) = 0`
  refine not_rel hmin (Ne.symm hxy) (a := -P.ivec x j) (b := P.ivec y j) (neg_ne_zero.mpr hj)
    fun k => ?_
  have hk := congrFun hc k
  have hj' := congrFun hc j
  simp only [Pi.smul_apply, smul_eq_mul, vec_apply] at hk hj'
  have : ((-P.ivec x j * P.ivec y k + P.ivec y j * P.ivec x k : ℤ) : ℝ) = 0 := by
    push_cast
    rw [← hk, ← hj']
    ring
  exact_mod_cast this

theorem finrank_pair (hmin : ∀ Q : ThreePres (Multiplicative (Fin n → ℤ)),
    Fintype.card P.S ≤ Fintype.card Q.S) {x y : P.S} (hxy : x ≠ y) :
    Module.finrank ℝ (Submodule.span ℝ ({P.vec x, P.vec y} : Set (Fin n → ℝ))) = 2 := by
  have hx : P.vec x ≠ 0 := by
    intro h
    apply ivec_ne_zero hmin x
    funext k
    simpa [vec_apply] using congrFun h k
  have hne : P.vec x ≠ P.vec y := fun h => smul_vec_ne hmin hxy 1 (by simpa using h)
  have hli : LinearIndepOn ℝ id ({P.vec x, P.vec y} : Set (Fin n → ℝ)) :=
    linearIndepOn_id_pair hx (smul_vec_ne hmin hxy)
  have := finrank_span_finset_eq_card (R := ℝ) (s := {P.vec x, P.vec y}) (by simpa using hli)
  rw [Finset.card_pair hne, Finset.coe_pair] at this
  exact this

variable (P) in
/-- **Lemma 3.10 of arXiv:2109.11952.** Let `|S|` be minimal among the 3-presentations of `ℤⁿ`.
Then every relation `r ∈ R` whose normal form is not the empty word (`r ≠ 1` in the free group)
is conjugate to `g^a h^b i^c` with `g, h, i ∈ S` distinct and `a, b, c ≠ 0`, and `dim r = 2`. -/
theorem lemma_3_10 (hmin : ∀ Q : ThreePres (Multiplicative (Fin n → ℤ)),
    Fintype.card P.S ≤ Fintype.card Q.S) {r : Word3 P.S} (hr : r ∈ P.R)
    (hne : r.toFreeGroup ≠ 1) :
    ∃ g h i : P.S, ∃ a b c : ℤ, g ≠ h ∧ h ≠ i ∧ g ≠ i ∧ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧
      IsConj r.toFreeGroup (FreeGroup.of g ^ a * FreeGroup.of h ^ b * FreeGroup.of i ^ c) ∧
      P.dimR r = 2 := by
  obtain ⟨w, hw, hrw⟩ := exists_isNormal_isConj r
  -- the normal form is trivial in `⟨S | R⟩`
  have hmk : PresentedGroup.mk (relSet P.R) w.toFreeGroup = 1 := by
    have h1 : PresentedGroup.mk (relSet P.R) r.toFreeGroup = 1 :=
      PresentedGroup.one_of_mem ⟨r, hr, rfl⟩
    have := (PresentedGroup.mk (relSet P.R)).map_isConj hrw
    rwa [h1, isConj_one_right] at this
  have hsupp := gens_eq_supp_of_isConj hw hrw
  have hcoord := (P.eq_one_iff _).mp hmk
  obtain ⟨l, hl⟩ := w
  match l, hl, hw, hrw, hmk, hsupp, hcoord with
  | [], _, _, hrw, _, _, _ =>
    exact absurd (isConj_one_right.mp (by simpa [Word3.toFreeGroup] using hrw.symm)) hne
  | [(x, a)], _, hw, _, _, _, hcoord =>
    exfalso
    have ha : a ≠ 0 := hw.2 (x, a) (by simp)
    apply ivec_ne_zero hmin x
    funext k
    have := hcoord k
    rw [Word3.toFreeGroup, coord_sylProd] at this
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this
    exact (mul_eq_zero.mp this).resolve_left ha
  | [(x, a), (y, b)], _, hw, _, _, _, hcoord =>
    exfalso
    have ha : a ≠ 0 := hw.2 (x, a) (by simp)
    have hxy : x ≠ y := by simpa using hw.1
    refine not_rel hmin hxy (b := b) ha fun k => ?_
    have := hcoord k
    rw [Word3.toFreeGroup, coord_sylProd] at this
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this
    linear_combination this
  | [(g, a), (h, b), (i, c)], _, hw, hrw, _, hsupp, hcoord =>
    have hnd := hw.1
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, not_or,
      List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true] at hnd
    have ha : a ≠ 0 := hw.2 (g, a) (by simp)
    have hb : b ≠ 0 := hw.2 (h, b) (by simp)
    have hc : c ≠ 0 := hw.2 (i, c) (by simp)
    refine ⟨g, h, i, a, b, c, hnd.1.1, hnd.2, hnd.1.2, ha, hb, hc,
      by simpa [Word3.toFreeGroup, mul_assoc] using hrw, ?_⟩
    -- the relation `a φ(g) + b φ(h) + c φ(i) = 0`
    have hlin : ∀ k, a * P.ivec g k + b * P.ivec h k + c * P.ivec i k = 0 := by
      intro k
      have := hcoord k
      rw [Word3.toFreeGroup, coord_sylProd] at this
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this
      linear_combination this
    have hgens : r.supp = {g, h, i} := by
      rw [← hsupp]; simp [Word3.gens]
    have h2 := finrank_pair hmin hnd.1.1
    have himg : (P.vec '' (({g, h, i} : Finset P.S) : Set P.S)) = {P.vec g, P.vec h, P.vec i} := by
      simp [Set.image_insert_eq]
    have hle : Submodule.span ℝ ({P.vec g, P.vec h} : Set (Fin n → ℝ)) ≤
        Submodule.span ℝ ({P.vec g, P.vec h, P.vec i} : Set (Fin n → ℝ)) :=
      Submodule.span_mono (by intro z hz; rcases hz with rfl | rfl <;> simp)
    have hge : Submodule.span ℝ ({P.vec g, P.vec h, P.vec i} : Set (Fin n → ℝ)) ≤
        Submodule.span ℝ ({P.vec g, P.vec h} : Set (Fin n → ℝ)) := by
      rw [Submodule.span_le]
      rintro z (rfl | rfl | rfl)
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
      · refine Submodule.mem_span_pair.mpr ⟨-(a / c : ℝ), -(b / c : ℝ), ?_⟩
        have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
        funext k
        have hk : (a : ℝ) * P.ivec g k + b * P.ivec h k + c * P.ivec i k = 0 := by
          exact_mod_cast hlin k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vec_apply]
        field_simp
        linear_combination -hk
    unfold dimR dimS
    rw [hgens, himg, le_antisymm hge hle, h2]

end ThreePres

end FreeAbelianPi1
