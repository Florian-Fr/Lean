module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Prod.Lex.Basic
public import TopComb.Trisp.ConeSpace

/-!
# Links, stars and deletions in trisps

Let `σ` be an `m`-simplex of a trisp given by gluing data. The simplices of the link of `σ` are the
pairs `(f, τ)` of a simplex `τ` and an order-preserving injection `f` with `B_f τ = σ`; the
dimension of `(f, τ)` is the number of the vertices of `τ` outside the image of `f`, minus one. The
face of `(f, τ)` along `φ` is `(g, B_h τ)`, where `h` is the order-preserving injection with image
the union of the images of `f` and `φ`, if the target of `φ` is identified with the complement of
the image of `f`, and `g` is `f`, seen as a map to the image of `h`.

In the definition a simplex of the link is a simplex `τ` whose vertices are numbered by the union of
the vertices of `σ` and `k + 1` further vertices, with an order of this union, such that `σ` is the
face spanned by its vertices (`TopComb.GluingData.LinkSimplex`). The numbers of the vertices do not
change under faces, so that the faces are restrictions.

The star of `σ` is the cone over the link.

## Main definitions and statements

* `TopComb.GluingData.link σ`: the link;
* `TopComb.GluingData.LinkSimplex.equivPairs`, `LinkSimplex.exists_restrict`: the simplices of the
  link are the pairs `(f, τ)`, and the faces are as above;
* `TopComb.GluingData.star σ`: the star, with the inclusion `starBase σ` of the link and the apex
  `starApex σ`;
* `TopComb.GluingData.contractibleSpace_star`: the star is contractible;
* `TopComb.GluingData.deletion σ`: the simplices without the face `σ`.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer, 2008, Section 2.3.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Opposite

open scoped Simplicial

namespace TopComb.GluingData

/-! ### Complementary faces -/

section ComplementaryFace

variable {m k : ℕ}

/-- The complement of the image of `f` has `k + 1` elements. -/
theorem card_compl_map (f : Fin (m + 1) ↪o Fin (k + m + 2)) :
    (Finset.univ.map f.toEmbedding)ᶜ.card = k + 1 := by
  rw [Finset.card_compl, Finset.card_map, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  omega

/-- The order-preserving injection onto the complement of the image of `f`. -/
def complFace (f : Fin (m + 1) ↪o Fin (k + m + 2)) : Fin (k + 1) ↪o Fin (k + m + 2) :=
  (Finset.univ.map f.toEmbedding)ᶜ.orderEmbOfFin (card_compl_map f)

/-- The image of `complFace f` is the complement of the image of `f`. -/
theorem range_complFace (f : Fin (m + 1) ↪o Fin (k + m + 2)) :
    Set.range (complFace f) = (Set.range f)ᶜ := by
  rw [complFace, Finset.range_orderEmbOfFin]
  ext i
  simp

/-- The images of `complFace f` and `f` are disjoint. -/
theorem complFace_ne (f : Fin (m + 1) ↪o Fin (k + m + 2)) (i : Fin (m + 1)) (j : Fin (k + 1)) :
    complFace f j ≠ f i := fun h => by
  have h' : complFace f j ∈ (Set.range f)ᶜ := range_complFace f ▸ Set.mem_range_self j
  exact h' ⟨i, h.symm⟩

/-- An order-preserving injection with values in the complement of the image of `f` is `complFace
f`. -/
theorem eq_complFace {f : Fin (m + 1) ↪o Fin (k + m + 2)} {h : Fin (k + 1) ↪o Fin (k + m + 2)}
    (hf : ∀ i j, h j ≠ f i) : h = complFace f :=
  Finset.orderEmbOfFin_unique' _ fun j => by
    simpa using fun i => (hf i j).symm

end ComplementaryFace

/-! ### Two interleaved ordered sets -/

/-- The vertices `0, …, m` of a simplex `σ` and `k + 1` further vertices, where the `j`-th one of
these comes after exactly `g j` vertices of `σ`. -/
def Shuffled {m k : ℕ} (_g : Fin (k + 1) → Fin (m + 2)) : Type := Fin (m + 1) ⊕ Fin (k + 1)

namespace Shuffled

variable {m k l : ℕ} {g : Fin (k + 1) → Fin (m + 2)}

instance : Fintype (Shuffled g) := inferInstanceAs (Fintype (_ ⊕ _))

/-- The number of all vertices. -/
theorem card_eq : Fintype.card (Shuffled g) = k + m + 2 := by
  refine Fintype.card_sum.trans ?_
  rw [Fintype.card_fin, Fintype.card_fin]
  omega

/-- The order of the vertices. -/
def key (g : Fin (k + 1) → Fin (m + 2)) (a : Shuffled g) : ℕ ×ₗ ℕ :=
  Sum.elim (fun i : Fin (m + 1) => toLex (2 * i.1 + 1, 0))
    (fun j : Fin (k + 1) => toLex (2 * (g j).1, j.1)) a

/-- Different vertices have different keys. -/
theorem key_injective : Function.Injective (key g) := by
  rintro (i | i) (j | j) h
  · have := congrArg (fun p => (ofLex p).1) h
    simp only [key, Sum.elim_inl, ofLex_toLex] at this
    exact congrArg Sum.inl (Fin.ext (by omega))
  · have := congrArg (fun p => (ofLex p).1) h
    simp only [key, Sum.elim_inl, Sum.elim_inr, ofLex_toLex] at this
    omega
  · have := congrArg (fun p => (ofLex p).1) h
    simp only [key, Sum.elim_inl, Sum.elim_inr, ofLex_toLex] at this
    omega
  · exact congrArg Sum.inr (Fin.ext (congrArg (fun p => (ofLex p).2) h))

instance : LinearOrder (Shuffled g) := LinearOrder.lift' (key g) key_injective

/-- The order of the vertices in terms of the keys. -/
theorem lt_iff {a b : Shuffled g} : a < b ↔ (ofLex (key g a)).1 < (ofLex (key g b)).1 ∨
    (ofLex (key g a)).1 = (ofLex (key g b)).1 ∧ (ofLex (key g a)).2 < (ofLex (key g b)).2 :=
  Prod.Lex.lt_iff

/-- The vertices of `σ`. -/
def inl (g : Fin (k + 1) → Fin (m + 2)) : Fin (m + 1) ↪o Shuffled g :=
  OrderEmbedding.ofStrictMono (fun i => (Sum.inl i : _ ⊕ _)) fun i j h => lt_iff.mpr <| by
    have h' : i.1 < j.1 := h
    exact .inl (show 2 * i.1 + 1 < 2 * j.1 + 1 by omega)

/-- The further vertices. -/
def inr (hg : Monotone g) : Fin (k + 1) ↪o Shuffled g :=
  OrderEmbedding.ofStrictMono (fun i => (Sum.inr i : _ ⊕ _)) fun i j h => lt_iff.mpr <| by
    have h' : (g i).1 ≤ (g j).1 := hg h.le
    rcases h'.lt_or_eq with h' | h'
    · exact .inl (show 2 * (g i).1 < 2 * (g j).1 by omega)
    · exact .inr ⟨show 2 * (g i).1 = 2 * (g j).1 by omega, h⟩

/-- The vertex `i` of `σ` comes before the further vertex `j` exactly if `i < g j`. -/
theorem inl_lt_inr_iff (hg : Monotone g) (i : Fin (m + 1)) (j : Fin (k + 1)) :
    inl g i < inr hg j ↔ i.castSucc < g j := by
  refine lt_iff.trans ?_
  change 2 * i.1 + 1 < 2 * (g j).1 ∨ 2 * i.1 + 1 = 2 * (g j).1 ∧ _ ↔ i.1 < (g j).1
  omega

/-- Every vertex is a vertex of `σ` or a further vertex. -/
theorem eq_inl_or_eq_inr (hg : Monotone g) (a : Shuffled g) :
    (∃ i, a = inl g i) ∨ ∃ j, a = inr hg j := by
  rcases a with i | j
  · exact .inl ⟨i, rfl⟩
  · exact .inr ⟨j, rfl⟩

/-- The vertices of `σ` are different from the further vertices. -/
theorem inl_ne_inr (hg : Monotone g) (i : Fin (m + 1)) (j : Fin (k + 1)) : inl g i ≠ inr hg j :=
  Sum.inl_ne_inr

/-- The map of the vertices that is given by a choice of some of the further vertices. -/
def mapRight (hg : Monotone g) (φ : Fin (l + 1) ↪o Fin (k + 1)) :
    Shuffled (g ∘ φ) ↪o Shuffled g :=
  OrderEmbedding.ofStrictMono (fun a => (Sum.map id φ a : _ ⊕ _)) fun a b h => by
    rcases a with i | i <;> rcases b with j | j
    · exact (inl g).strictMono ((inl (g ∘ φ)).lt_iff_lt.mp h)
    · exact (inl_lt_inr_iff hg i (φ j)).mpr
        ((inl_lt_inr_iff (g := g ∘ φ) (hg.comp φ.monotone) i j).mp h)
    · rcases (lt_iff (g := g ∘ φ)).mp h with h' | h'
      · exact lt_iff.mpr (.inl h')
      · have h'' : 2 * (g (φ i)).1 = 2 * j.1 + 1 := h'.1
        omega
    · exact (inr hg).strictMono (φ.strictMono ((inr (hg.comp φ.monotone)).lt_iff_lt.mp h))

/-- The numbering of the vertices. -/
def enum (g : Fin (k + 1) → Fin (m + 2)) : Fin (k + m + 2) ≃o Shuffled g :=
  Fintype.orderIsoFinOfCardEq _ card_eq

/-- The map of the numbers of the vertices that is given by a choice of some of the further
vertices. -/
def hull (hg : Monotone g) (φ : Fin (l + 1) ↪o Fin (k + 1)) :
    Fin (l + m + 2) ↪o Fin (k + m + 2) :=
  (enum (g ∘ φ)).toOrderEmbedding.trans
    ((mapRight hg φ).trans (enum g).symm.toOrderEmbedding)

/-- The map `hull` in terms of the vertices. -/
theorem hull_symm_apply (hg : Monotone g) (φ : Fin (l + 1) ↪o Fin (k + 1))
    (a : Shuffled (g ∘ φ)) :
    hull hg φ ((enum (g ∘ φ)).symm a) = (enum g).symm (mapRight hg φ a) :=
  congrArg (fun a => (enum g).symm (mapRight hg φ a)) ((enum (g ∘ φ)).apply_symm_apply a)

end Shuffled

/-! ### The link -/

section Link

variable {S S' : GluingData.{u}} {m k l : ℕ}

/-- A `k`-simplex of the link of the `m`-simplex `σ`: a simplex with the vertices of `σ` and
`k + 1` further vertices, which has `σ` as the face spanned by the vertices of `σ`. The number of
vertices of `σ` before the further vertex `j` is `place j`. -/
@[ext]
structure LinkSimplex (σ : S.Simplex m) (k : ℕ) : Type u where
  /-- The number of vertices of `σ` before a further vertex. -/
  place : Fin (k + 1) → Fin (m + 2)
  /-- The further vertices are ordered. -/
  monotone : Monotone place
  /-- The simplex spanned by all vertices. -/
  simplex : S.SimplexOn (Shuffled place)
  /-- The face spanned by the vertices of `σ` is `σ`. -/
  restrict_inl : simplex.restrict (Shuffled.inl place) = .ofSimplex σ

namespace LinkSimplex

variable {σ : S.Simplex m}

/-- The faces of a simplex of the link. -/
def restrict (φ : Fin (l + 1) ↪o Fin (k + 1)) (c : LinkSimplex σ k) : LinkSimplex σ l where
  place := c.place ∘ φ
  monotone := c.monotone.comp φ.monotone
  simplex := c.simplex.restrict (Shuffled.mapRight c.monotone φ)
  restrict_inl := c.restrict_inl

/-- The faces of the simplices of the link are compatible with compositions. -/
theorem restrict_trans {l' : ℕ} (φ : Fin (l + 1) ↪o Fin (k + 1))
    (ψ : Fin (l' + 1) ↪o Fin (l + 1)) (c : LinkSimplex σ k) :
    c.restrict (ψ.trans φ) = (c.restrict φ).restrict ψ := by
  have h : Shuffled.mapRight c.monotone (ψ.trans φ) =
      (Shuffled.mapRight (c.monotone.comp φ.monotone) ψ).trans
        (Shuffled.mapRight c.monotone φ) := by
    refine DFunLike.ext _ _ ?_
    rintro (a | a) <;> rfl
  exact LinkSimplex.ext rfl (heq_of_eq (congrArg (fun e => c.simplex.restrict e) h))

/-- The face along the identity is the simplex. -/
theorem restrict_refl (c : LinkSimplex σ k) : c.restrict (.refl _) = c := by
  refine LinkSimplex.ext rfl (heq_of_eq ?_)
  refine congrArg (fun e : Shuffled c.place ↪o Shuffled c.place =>
    c.simplex.restrict e) (DFunLike.ext _ (RelEmbedding.refl _) ?_)
  rintro (a | a) <;> rfl

/-- The positions of the vertices of `σ` in the simplex spanned by all vertices. -/
def pos (c : LinkSimplex σ k) : Fin (m + 1) ↪o Fin (k + m + 2) :=
  (Shuffled.inl c.place).trans (Shuffled.enum c.place).symm.toOrderEmbedding

/-- The simplex spanned by all vertices. -/
def total (c : LinkSimplex σ k) : S.Simplex (k + m + 1) :=
  c.simplex.toSimplex (n := k + m + 1) (Shuffled.enum c.place)

/-- The positions of the further vertices. -/
theorem complFace_pos (c : LinkSimplex σ k) : complFace c.pos =
    (Shuffled.inr c.monotone).trans (Shuffled.enum c.place).symm.toOrderEmbedding :=
  (eq_complFace fun i j h => Shuffled.inl_ne_inr c.monotone i j
    ((Shuffled.enum c.place).symm.injective h).symm).symm

/-- The order of the positions of a vertex of `σ` and a further vertex. -/
theorem pos_lt_complFace_pos_iff (c : LinkSimplex σ k) (i : Fin (m + 1)) (j : Fin (k + 1)) :
    c.pos i < complFace c.pos j ↔ i.castSucc < c.place j := by
  rw [complFace_pos]
  exact (Shuffled.enum c.place).symm.lt_iff_lt.trans (Shuffled.inl_lt_inr_iff c.monotone i j)

/-- The simplex `c.total`, with the vertices numbered as before, is `c.simplex`. -/
theorem restrict_total (c : LinkSimplex σ k) :
    (SimplexOn.ofSimplex c.total).restrict (Shuffled.enum c.place).symm.toOrderEmbedding =
      c.simplex := SimplexOn.restrict_toSimplex (n := k + m + 1) _ _

/-- The face of `c.total` spanned by the vertices of `σ` is `σ`: this is `B_f τ = σ`. -/
theorem faceEmb_pos_total (c : LinkSimplex σ k) : faceEmb c.pos c.total = σ := by
  have h := congrArg (SimplexOn.restrict (Shuffled.inl c.place)) c.restrict_total
  rw [c.restrict_inl] at h
  exact (congrArg (fun s : S.SimplexOn _ => s.val m (.refl _)) h).trans (faceEmb_refl σ)

/-- **A simplex of the link is determined by the simplex spanned by all vertices and the
positions of the vertices of `σ`.** -/
theorem ext_total {c d : LinkSimplex σ k} (hp : c.pos = d.pos) (ht : c.total = d.total) :
    c = d := by
  have h : c.place = d.place := funext fun j => by
    have key (i : Fin (m + 1)) : i.castSucc < c.place j ↔ i.castSucc < d.place j := by
      rw [← pos_lt_complFace_pos_iff, ← pos_lt_complFace_pos_iff, hp]
    have aux {a b : Fin (m + 2)} (h : ∀ i : Fin (m + 1), i.castSucc < a → i.castSucc < b) :
        a ≤ b := by
      by_contra hab
      have hab' := not_le.mp hab
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr (hab'.trans_le (Fin.le_last a)).ne
      exact (h i hab').false
    exact le_antisymm (aux fun i => (key i).mp) (aux fun i => (key i).mpr)
  obtain ⟨g, hg, s, hs⟩ := c
  obtain ⟨g', hg', s', hs'⟩ := d
  obtain rfl : g = g' := h
  obtain rfl : s = s' := SimplexOn.toSimplex_injective (n := k + m + 1) _ ht
  rfl

/-- For a simplex `τ` with the face `B_f τ = σ` there is a simplex of the link of `σ`. -/
theorem exists_total_eq (f : Fin (m + 1) ↪o Fin (k + m + 2)) (τ : S.Simplex (k + m + 1))
    (h : faceEmb f τ = σ) : ∃ c : LinkSimplex σ k, c.pos = f ∧ c.total = τ := by
  have hex (j : Fin (k + 1)) : ∃ p : Fin (m + 2), ∀ i, i.castSucc < p ↔ f i < complFace f j := by
    by_cases hj : ∃ i, ¬ f i < complFace f j
    · obtain ⟨i₀, h₀, hmin⟩ := wellFounded_lt.has_min {i | ¬ f i < complFace f j} hj
      refine ⟨i₀.castSucc, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
      · by_contra hi'
        exact hmin i hi' hi
      · by_contra hi'
        exact h₀ ((f.monotone (not_lt.mp hi')).trans_lt hi)
    · refine ⟨Fin.last _, fun i => ⟨fun _ => ?_, fun _ => Fin.castSucc_lt_last i⟩⟩
      by_contra hi
      exact hj ⟨i, hi⟩
  choose g hg using hex
  have hmono : Monotone g := fun a b hab => by
    by_contra hlt
    have hlt' := not_le.mp hlt
    obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr (hlt'.trans_le (Fin.le_last (g a))).ne
    rw [← hi] at hlt'
    exact absurd ((hg b i).mpr (((hg a i).mp hlt').trans_le ((complFace f).monotone hab)))
      (hi ▸ lt_irrefl _)
  let e₀ : Shuffled g → Fin (k + m + 2) := Sum.elim f (complFace f)
  have he₀ : StrictMono e₀ := by
    rintro (i | i) (j | j) hab
    · exact f.strictMono ((Shuffled.inl g).lt_iff_lt.mp hab)
    · exact (hg j i).mp ((Shuffled.inl_lt_inr_iff hmono i j).mp hab)
    · refine lt_of_le_of_ne (not_lt.mp fun h' => ?_) (complFace_ne f j i)
      exact hab.asymm ((Shuffled.inl_lt_inr_iff hmono j i).mpr ((hg i j).mpr h'))
    · exact (complFace f).strictMono ((Shuffled.inr hmono).lt_iff_lt.mp hab)
  have he : ∀ a, (Shuffled.enum g).symm a = e₀ a := by
    intro a
    have h1 := Subsingleton.elim (α := Fin (k + m + 2) ≃o Fin (k + m + 2)) (.refl _)
      ((Shuffled.enum g).trans (he₀.orderIsoOfSurjective _
        ((Fintype.bijective_iff_injective_and_card
        e₀).mpr ⟨he₀.injective, by rw [Shuffled.card_eq, Fintype.card_fin]⟩).2))
    have h2 := DFunLike.congr_fun h1 ((Shuffled.enum g).symm a)
    exact h2.trans (congrArg e₀ ((Shuffled.enum g).apply_symm_apply a))
  have hinl : (Shuffled.inl g).trans (Shuffled.enum g).symm.toOrderEmbedding = f := by
    ext i : 1
    exact he _
  refine ⟨⟨g, hmono, (SimplexOn.ofSimplex (n := k + m + 1) τ).restrict
    (Shuffled.enum g).symm.toOrderEmbedding, ?_⟩, hinl,
    SimplexOn.toSimplex_restrict_symm (n := k + m + 1) _ τ⟩
  refine .trans ?_ ((SimplexOn.restrict_ofSimplex (n := k + m + 1) τ f).trans (congrArg _ h))
  rw [← hinl]
  rfl

variable (σ k) in
/-- **The simplices of the link** (p. 31): the pairs `(f, τ)` of an order-preserving injection `f`
and a simplex `τ` with `B_f τ = σ`. -/
def equivPairs : LinkSimplex σ k ≃
    {p : (Fin (m + 1) ↪o Fin (k + m + 2)) × S.Simplex (k + m + 1) // faceEmb p.1 p.2 = σ} :=
  Equiv.ofBijective (fun c => ⟨(c.pos, c.total), c.faceEmb_pos_total⟩) <| by
    constructor
    · intro c d h
      exact ext_total (congrArg (·.1.1) h) (congrArg (·.1.2) h)
    · rintro ⟨⟨f, τ⟩, h⟩
      obtain ⟨c, hf, ht⟩ := exists_total_eq f τ h
      exact ⟨c, Subtype.ext (Prod.ext hf ht)⟩

/-- **The faces of the simplices of the link** (p. 31). The face of `(f, τ)` along `φ` is
`(g, B_h τ)`, where the image of `h` is the union of the images of `f` and of `φ`, seen as a map to
the complement of the image of `f`, and `g` is `f`, seen as a map to the image of `h`. -/
theorem exists_restrict (φ : Fin (l + 1) ↪o Fin (k + 1)) (c : LinkSimplex σ k) :
    ∃ h : Fin (l + m + 2) ↪o Fin (k + m + 2), (c.restrict φ).total = faceEmb h c.total ∧
      (c.restrict φ).pos.trans h = c.pos ∧
      (complFace (c.restrict φ).pos).trans h = φ.trans (complFace c.pos) := by
  refine ⟨Shuffled.hull c.monotone φ, ?_, ?_, ?_⟩
  · exact (congrArg (fun s : S.SimplexOn _ => s.val (l + m + 1)
      ((Shuffled.enum (c.place ∘ φ)).toOrderEmbedding.trans (Shuffled.mapRight c.monotone φ)))
      c.restrict_total).symm
  · exact DFunLike.ext _ _ fun i => Shuffled.hull_symm_apply c.monotone φ (Shuffled.inl _ i)
  · rw [complFace_pos, complFace_pos]
    exact DFunLike.ext _ _ fun i => Shuffled.hull_symm_apply c.monotone φ
      (Shuffled.inr (c.monotone.comp φ.monotone) i)

/-- The face of a simplex of the link that is spanned by the further vertices. -/
def rest (c : LinkSimplex σ k) : S.Simplex k := c.simplex.val k (Shuffled.inr c.monotone)

/-- The face spanned by the further vertices in terms of `c.total`. -/
theorem rest_eq (c : LinkSimplex σ k) : c.rest = faceEmb (complFace c.pos) c.total := by
  rw [rest, ← c.restrict_total, complFace_pos]
  rfl

/-- The faces of the face spanned by the further vertices. -/
theorem rest_restrict (φ : Fin (l + 1) ↪o Fin (k + 1)) (c : LinkSimplex σ k) :
    (c.restrict φ).rest = faceEmb φ c.rest :=
  c.simplex.val_trans l k φ (Shuffled.inr c.monotone)

end LinkSimplex

/-- **The link of a simplex of a trisp.** -/
def link (σ : S.Simplex m) : GluingData.{u} :=
  ofFaces (LinkSimplex σ) (fun φ => LinkSimplex.restrict φ)
    (fun g f c => LinkSimplex.restrict_trans f g c) LinkSimplex.restrict_refl

/-- The map of the link of `σ` to the trisp: it sends `(f, τ)` to the face of `τ` that is opposite
to `σ`. -/
def linkMap (σ : S.Simplex m) : link σ ⟶ S where
  app n := ↾fun c : LinkSimplex σ n.unop.len => c.rest
  naturality a b f := by
    ext c
    exact LinkSimplex.rest_restrict (SemiSimplexCategory.homEquiv f.unop) c

/-- The vertices of the link of `σ` that come after all vertices of `σ`. -/
def afterVertices (σ : S.Simplex m) : Set ((link σ).Simplex 0) :=
  {c | LinkSimplex.place c 0 = Fin.last (m + 1)}

/-- The `i`-th vertex of a simplex of the link comes after all vertices of `σ` exactly if its place
is the last one. -/
theorem vertex_mem_afterVertices_iff {σ : S.Simplex m} (c : (link σ).Simplex k)
    (i : Fin (k + 1)) :
    vertex c i ∈ afterVertices σ ↔ LinkSimplex.place c i = Fin.last (m + 1) := by
  rw [← SimplexOn.vertex_ofSimplex]
  rfl

/-- In a simplex of the link the vertices that come after all vertices of `σ` come last. -/
theorem isCut_afterVertices (σ : S.Simplex m) : (link σ).IsCut (afterVertices σ) := by
  intro n c i j hij h
  rw [vertex_mem_afterVertices_iff] at h ⊢
  exact le_antisymm (Fin.le_last _) (h ▸ LinkSimplex.monotone c hij)

/-- **The star of a simplex of a trisp**: the cone over the link of `σ`. Its apex is denoted by `σ`
as well; it comes after the vertices of the link, except those that come after all vertices of
`σ`. -/
def star (σ : S.Simplex m) : GluingData.{u} := (link σ).cone (afterVertices σ)

/-- The inclusion of the link in the star. -/
def starBase (σ : S.Simplex m) : link σ ⟶ star σ := coneBase (link σ) (afterVertices σ)

/-- The apex of the star. -/
def starApex (σ : S.Simplex m) : (star σ).Simplex 0 := coneApex (link σ) (afterVertices σ)

/-- **The star of a simplex is contractible.** -/
theorem contractibleSpace_star (σ : S.Simplex m) : ContractibleSpace (star σ).Space :=
  contractibleSpace_cone (isCut_afterVertices σ)

/-! ### The deletion -/

/-- **The deletion of a simplex of a trisp**: the simplices that do not have the face `σ`. -/
def deletion (σ : S.Simplex m) : GluingData.{u} :=
  ofFaces (fun n => {τ : S.Simplex n // ∀ f : Fin (m + 1) ↪o Fin (n + 1), faceEmb f τ ≠ σ})
    (fun f τ => ⟨faceEmb f τ.1, fun g h => τ.2 (g.trans f) ((faceEmb_trans g f τ.1).trans h)⟩)
    (fun g f τ => Subtype.ext (faceEmb_trans g f τ.1)) fun τ => Subtype.ext (faceEmb_refl τ.1)

/-- The inclusion of the deletion. -/
def deletionι (σ : S.Simplex m) : deletion σ ⟶ S where
  app n := ↾fun τ : {τ : S.Simplex n.unop.len // _} => τ.1
  naturality a b f := by
    ext τ
    exact (faceEmb_eq_face _ _).trans (map_op_eq_face f.unop _).symm

/-- The deletion is contained in the trisp. -/
theorem deletionι_app_injective (σ : S.Simplex m) (n : ℕ) :
    Function.Injective ((deletionι σ).app (op ⦋n⦌ₛ)) := fun _ _ h => Subtype.ext h

/-- The simplices of the deletion are those without the face `σ`. -/
theorem range_deletionι_app (σ : S.Simplex m) (n : ℕ) :
    Set.range ((deletionι σ).app (op ⦋n⦌ₛ)) = {τ | ∀ f, faceEmb f τ ≠ σ} :=
  Set.ext fun τ => ⟨fun ⟨a, h⟩ => h ▸ a.2, fun h => ⟨⟨τ, h⟩, rfl⟩⟩

end Link

end TopComb.GluingData
