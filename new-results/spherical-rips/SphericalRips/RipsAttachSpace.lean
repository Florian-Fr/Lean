import SphericalRips.RipsAttHomAttach
import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# The attaching space `Q ∪_f D`

Manuscript, Section `sec:second`: `Y_d = Q_d ∪_f D_*`, the space obtained from `Q_d` by attaching
the disk bundle `D_*` along its boundary `S_*` through `f : S_* → Q_d`.

For spaces `Q`, `D`, a subset `S ⊆ D` and a continuous map `f : S → Q`, `AttSp S f` is the quotient
of `Q ⊔ D` identifying each `s ∈ S` with `f s`. It is presented as the kernel of the normal form
`attNF` (`inl q ↦ inl q`, `inr s ↦ inl (f s)` for `s ∈ S`, `inr x ↦ inr x` otherwise), so no
equivalence closure is needed. With `attIn : Q → Q ∪_f D` and `attDk : D → Q ∪_f D`:

* `isPushout_attSp`: the square `S → D`, `f : S → Q`, `attDk`, `attIn` is a pushout in `TopCat`
  (the form consumed by the library gluing lemma
  `TopComb.exists_homotopyEquiv_of_isPushout_of_isPushout`);
* `isAttachment_attSp`: for closed `S`, the attachment satisfies
  `SphericalRips.AttHom.IsAttachment S (range attIn) attDk` (closed image of `Q`, injectivity off
  `S`, quotient topology of `range attIn ⊔ D`), the hypothesis of the excision results of
  `SphericalRips.AttHom`;
* `isClosedEmbedding_attIn`: `Q → Q ∪_f D` is a closed embedding (for closed `S`).
-/

noncomputable section

open CategoryTheory Set Topology

namespace SphericalRips.Attach

variable {D Q : Type} [TopologicalSpace D] [TopologicalSpace Q] (S : Set D) (f : C(S, Q))

open scoped Classical in
/-- The normal form on `Q ⊔ D`: points of `S` are sent to their images in `Q`. -/
def attNF : Q ⊕ D → Q ⊕ D
  | .inl q => .inl q
  | .inr x => if h : x ∈ S then .inl (f ⟨x, h⟩) else .inr x

/-- The identification `s ~ f s`. -/
def attSetoid : Setoid (Q ⊕ D) := Setoid.ker (attNF S f)

/-- **The attaching space `Q ∪_f D`.** -/
def AttSp : Type := Quotient (attSetoid S f)

instance : TopologicalSpace (AttSp S f) := by unfold AttSp; infer_instance

/-- The quotient map `Q ⊔ D → Q ∪_f D`. -/
def attMk : Q ⊕ D → AttSp S f := Quotient.mk _

theorem isQuotientMap_attMk : IsQuotientMap (attMk S f) := isQuotientMap_quotient_mk'

theorem attMk_eq_iff {a b : Q ⊕ D} : attMk S f a = attMk S f b ↔ attNF S f a = attNF S f b :=
  Quotient.eq

/-- `Q → Q ∪_f D`. -/
def attIn : C(Q, AttSp S f) :=
  ⟨fun q => attMk S f (.inl q), (isQuotientMap_attMk S f).continuous.comp continuous_inl⟩

/-- `D → Q ∪_f D`. -/
def attDk : C(D, AttSp S f) :=
  ⟨fun x => attMk S f (.inr x), (isQuotientMap_attMk S f).continuous.comp continuous_inr⟩

theorem attNF_inr_of_mem {x : D} (h : x ∈ S) : attNF S f (.inr x) = .inl (f ⟨x, h⟩) := by
  simp [attNF, h]

theorem attNF_inr_of_not_mem {x : D} (h : x ∉ S) : attNF S f (.inr x) = .inr x := by
  simp [attNF, h]

theorem attDk_of_mem {x : D} (h : x ∈ S) : attDk S f x = attIn S f (f ⟨x, h⟩) :=
  (attMk_eq_iff S f).mpr (by rw [attNF_inr_of_mem S f h]; rfl)

theorem attDk_comp_incl (s : S) : attDk S f s = attIn S f (f s) := attDk_of_mem S f s.2

theorem attIn_injective : Function.Injective (attIn S f) := by
  intro q q' h
  have := (attMk_eq_iff S f).mp h
  simpa [attNF] using this

theorem attDk_not_mem_range {x : D} (hx : x ∉ S) : attDk S f x ∉ range (attIn S f) := by
  rintro ⟨q, hq⟩
  have := (attMk_eq_iff S f).mp hq
  rw [attNF_inr_of_not_mem S f hx] at this
  simp [attNF] at this

theorem attDk_injOn : InjOn (attDk S f) Sᶜ := by
  intro x hx x' hx' h
  have := (attMk_eq_iff S f).mp h
  rw [attNF_inr_of_not_mem S f hx, attNF_inr_of_not_mem S f hx'] at this
  simpa using this

theorem attMk_surjective : Function.Surjective (attMk S f) := Quotient.mk_surjective

/-- Every point is in the image of `Q` or of `D`. -/
theorem attSp_cases (y : AttSp S f) : (∃ q, attIn S f q = y) ∨ ∃ x, attDk S f x = y := by
  obtain ⟨a | x, rfl⟩ := attMk_surjective S f y
  · exact Or.inl ⟨a, rfl⟩
  · exact Or.inr ⟨x, rfl⟩

/-- Maps out of `Q ∪_f D`. -/
def attDesc {W : Type} [TopologicalSpace W] (u : C(D, W)) (v : C(Q, W))
    (h : ∀ s : S, u s = v (f s)) : C(AttSp S f, W) :=
  ⟨Quotient.lift (Sum.elim v u) fun a b hab => by
      have hab : attNF S f a = attNF S f b := hab
      have key : ∀ c, Sum.elim v u c = Sum.elim v u (attNF S f c) := by
        rintro (q | x)
        · rfl
        · by_cases hx : x ∈ S
          · rw [attNF_inr_of_mem S f hx]; exact h ⟨x, hx⟩
          · rw [attNF_inr_of_not_mem S f hx]
      rw [key a, key b, hab],
    (isQuotientMap_attMk S f).continuous_iff.mpr
      (continuous_sum_dom.mpr ⟨v.continuous, u.continuous⟩)⟩

@[simp] theorem attDesc_attIn {W : Type} [TopologicalSpace W] (u : C(D, W)) (v : C(Q, W))
    (h : ∀ s : S, u s = v (f s)) (q : Q) : attDesc S f u v h (attIn S f q) = v q := rfl

@[simp] theorem attDesc_attDk {W : Type} [TopologicalSpace W] (u : C(D, W)) (v : C(Q, W))
    (h : ∀ s : S, u s = v (f s)) (x : D) : attDesc S f u v h (attDk S f x) = u x := rfl

theorem attSp_hom_ext {W : Type} [TopologicalSpace W] {F F' : C(AttSp S f, W)}
    (h1 : ∀ q, F (attIn S f q) = F' (attIn S f q)) (h2 : ∀ x, F (attDk S f x) = F' (attDk S f x)) :
    F = F' := by
  ext y
  rcases attSp_cases S f y with ⟨q, rfl⟩ | ⟨x, rfl⟩
  · exact h1 q
  · exact h2 x

/-- The inclusion `S → D`. -/
def sIncl : C(S, D) := ⟨Subtype.val, continuous_subtype_val⟩

/-- **`Q ∪_f D` is the pushout** of `S → D` and `f : S → Q` in `TopCat`. -/
theorem isPushout_attSp :
    IsPushout (TopCat.ofHom (sIncl S)) (TopCat.ofHom f) (TopCat.ofHom (attDk S f))
      (TopCat.ofHom (attIn S f)) := by
  have hcond : ∀ (s : Limits.PushoutCocone (TopCat.ofHom (sIncl S)) (TopCat.ofHom f)) (a : S),
      s.inl.hom (sIncl S a) = s.inr.hom (f a) :=
    fun s a => ConcreteCategory.congr_hom s.condition a
  refine ⟨⟨by ext a; exact attDk_comp_incl S f a⟩, ⟨Limits.PushoutCocone.IsColimit.mk _
    (fun s => TopCat.ofHom (attDesc S f s.inl.hom s.inr.hom (hcond s)))
    (fun s => ?_) (fun s => ?_) fun s mm hl hr => ?_⟩⟩
  · ext x; rfl
  · ext q; rfl
  · ext y
    rcases attSp_cases S f y with ⟨q, rfl⟩ | ⟨x, rfl⟩
    · exact ConcreteCategory.congr_hom hr q
    · exact ConcreteCategory.congr_hom hl x

theorem preimage_range_attIn :
    attMk S f ⁻¹' range (attIn S f) = range Sum.inl ∪ Sum.inr '' S := by
  ext a
  rcases a with q | x
  · exact ⟨fun _ => Or.inl ⟨q, rfl⟩, fun _ => ⟨q, rfl⟩⟩
  · constructor
    · rintro ⟨q, hq⟩
      by_cases hx : x ∈ S
      · exact Or.inr ⟨x, hx, rfl⟩
      · exact absurd ⟨q, hq⟩ (attDk_not_mem_range S f hx)
    · rintro (⟨q, hq⟩ | ⟨x', hx', hxx⟩)
      · cases hq
      · cases hxx
        exact ⟨f ⟨x, hx'⟩, (attDk_of_mem S f hx').symm⟩

theorem isClosed_range_attIn (hS : IsClosed S) : IsClosed (range (attIn S f)) := by
  rw [← (isQuotientMap_attMk S f).isClosed_preimage, preimage_range_attIn, isClosed_sum_iff]
  constructor
  · convert isClosed_univ
    ext q; simp
  · convert hS using 1
    ext x; simp

/-- `Q → Q ∪_f D` is a closed embedding. -/
theorem isClosedEmbedding_attIn (hS : IsClosed S) : IsClosedEmbedding (attIn S f) := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap (attIn S f).continuous
    (attIn_injective S f) fun K hK => ?_
  rw [← (isQuotientMap_attMk S f).isClosed_preimage, isClosed_sum_iff]
  constructor
  · convert hK using 1
    ext q
    simp only [mem_preimage, mem_image]
    exact ⟨fun ⟨q', hq', h⟩ => (attIn_injective S f h) ▸ hq', fun h => ⟨q, h, rfl⟩⟩
  · have : Sum.inr ⁻¹' (attMk S f ⁻¹' (attIn S f '' K)) =
        (Subtype.val : S → D) '' (f ⁻¹' K) := by
      ext x
      simp only [mem_preimage, mem_image, Subtype.exists, exists_and_right, exists_eq_right]
      constructor
      · rintro ⟨q, hq, h⟩
        have hx : x ∈ S := by
          by_contra hx
          exact attDk_not_mem_range S f hx ⟨q, h⟩
        refine ⟨hx, ?_⟩
        have : attIn S f (f ⟨x, hx⟩) = attIn S f q := by
          rw [← attDk_of_mem S f hx]; exact h.symm
        rw [attIn_injective S f this]; exact hq
      · rintro ⟨hx, hK'⟩
        exact ⟨f ⟨x, hx⟩, hK', (attDk_of_mem S f hx).symm⟩
    rw [this]
    exact hS.isClosedEmbedding_subtypeVal.isClosedMap _ (hK.preimage f.continuous)

/-- **`Q ∪_f D` is an attachment** in the sense of `SphericalRips.AttHom.IsAttachment`. -/
theorem isAttachment_attSp (hS : IsClosed S) :
    AttHom.IsAttachment S (range (attIn S f)) (attDk S f) where
  isClosed_sub := isClosed_range_attIn S f hS
  mapsTo x hx := ⟨f ⟨x, hx⟩, (attDk_of_mem S f hx).symm⟩
  not_mem x hx := attDk_not_mem_range S f hx
  injOn := attDk_injOn S f
  cover y hy := by
    rcases attSp_cases S f y with ⟨q, rfl⟩ | ⟨x, rfl⟩
    · exact absurd ⟨q, rfl⟩ hy
    · exact ⟨x, rfl⟩
  isQuotientMap := by
    have hcont : Continuous (Sum.elim (Subtype.val : range (attIn S f) → AttSp S f)
        (attDk S f)) :=
      continuous_sum_dom.mpr ⟨continuous_subtype_val, (attDk S f).continuous⟩
    refine ⟨⟨le_antisymm (fun U hU => ?_) hcont.coinduced_le⟩, fun y => ?_⟩
    · rw [isOpen_coinduced, isOpen_sum_iff] at hU
      obtain ⟨hU1, hU2⟩ := hU
      rw [← (isQuotientMap_attMk S f).isOpen_preimage, isOpen_sum_iff]
      refine ⟨?_, hU2⟩
      have hc : Continuous fun q : Q => (⟨attIn S f q, q, rfl⟩ : range (attIn S f)) :=
        (attIn S f).continuous.subtype_mk _
      exact hU1.preimage hc
    · rcases attSp_cases S f y with ⟨q, rfl⟩ | ⟨x, rfl⟩
      · exact ⟨.inl ⟨_, q, rfl⟩, rfl⟩
      · exact ⟨.inr x, rfl⟩

end SphericalRips.Attach
