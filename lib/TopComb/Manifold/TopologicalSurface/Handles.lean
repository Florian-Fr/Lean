module

public import TopComb.Manifold.Surface.A3NormalForm

/-!
# Attaching discs to compact subsets of a surface

For subsets `N` and `B` of a Hausdorff space `M`, `ModelOn N B` says that the subspace `N` has a
polygon complex model (`TopComb.Surface.HasModel`) with free boundary `B ∩ N`. The closure of
polygon complex models under topological handles gives the three elementary steps of the
construction of such models inside `M`: a disc disjoint from `N` (`ModelOn.disc`), a rectangle
that meets `N` in two opposite sides (`ModelOn.band`), and a disc that meets `N` in its boundary
circle (`ModelOn.cap`).

## Main definitions and results

* `TopComb.Surface.ModelOn`: a polygon complex model of a subset.
* `TopComb.Surface.ModelOn.handle`: attaching a handle of any index.
* `TopComb.Surface.ModelOn.disc`, `TopComb.Surface.ModelOn.band`, `TopComb.Surface.ModelOn.cap`.
-/

@[expose] public section

open Set Topology Function CategoryTheory Limits

noncomputable section

universe u

namespace TopComb.Surface

/-! ### A set-level criterion for pushouts -/

/-- **Pushouts of compact Hausdorff spaces.** A commutative square of continuous maps between
compact Hausdorff spaces, with `m`, `j` and the restriction of `χ` off the range of `m` injective,
is a pushout in `TopCat` when `j` and `χ` are jointly surjective and their images meet only as the
square prescribes. -/
theorem isPushout_of_compact {A X D Y : Type u} [TopologicalSpace A] [TopologicalSpace X]
    [TopologicalSpace D] [TopologicalSpace Y] [CompactSpace X] [CompactSpace D] [T2Space Y]
    (α : TopCat.of A ⟶ TopCat.of X) (m : TopCat.of A ⟶ TopCat.of D) (j : TopCat.of X ⟶ TopCat.of Y)
    (χ : TopCat.of D ⟶ TopCat.of Y) (w : ∀ a, j (α a) = χ (m a)) (hj : Injective j)
    (hχ : Injective χ) (hs : ∀ y, (∃ x, j x = y) ∨ ∃ d, χ d = y)
    (hm : ∀ x d, j x = χ d → ∃ a, α a = x ∧ m a = d) : IsPushout α m j χ := by
  classical
  have w' : α ≫ j = m ≫ χ := TopCat.ext fun a => w a
  have key : ∀ (T : TopCat.{u}) (p : TopCat.of X ⟶ T) (q : TopCat.of D ⟶ T), α ≫ p = m ≫ q →
      ∃ d : TopCat.of Y ⟶ T, j ≫ d = p ∧ χ ≫ d = q := by
    intro T p q hpq
    have hpq' : ∀ a, p (α a) = q (m a) := fun a => congrArg (fun f => f a) hpq
    let F : Y → T := fun y => if h : ∃ x, j x = y then p h.choose
      else q ((hs y).resolve_left h).choose
    have hF₁ : ∀ x, F (j x) = p x := by
      intro x
      have h : ∃ x', j x' = j x := ⟨x, rfl⟩
      simp only [F, h, ↓reduceDIte]
      rw [hj h.choose_spec]
    have hF₂ : ∀ d, F (χ d) = q d := by
      intro d
      by_cases h : ∃ x, j x = χ d
      · obtain ⟨x, hx⟩ := h
        obtain ⟨a, rfl, rfl⟩ := hm x d hx
        rw [← w, hF₁, hpq']
      · simp only [F, h, ↓reduceDIte]
        rw [hχ ((hs _).resolve_left h).choose_spec]
    have hFc : Continuous F := by
      refine continuous_iff_isClosed.2 fun C hC => ?_
      have h3 : F ⁻¹' C = j '' (p ⁻¹' C) ∪ χ '' (q ⁻¹' C) := by
        ext y
        constructor
        · intro hy
          rcases hs y with ⟨x, rfl⟩ | ⟨d, rfl⟩
          · exact .inl ⟨x, by rwa [mem_preimage, ← hF₁], rfl⟩
          · exact .inr ⟨d, by rwa [mem_preimage, ← hF₂], rfl⟩
        · rintro (⟨x, hx, rfl⟩ | ⟨d, hd, rfl⟩)
          · rwa [mem_preimage, hF₁]
          · rwa [mem_preimage, hF₂]
      rw [h3]
      exact ((hC.preimage p.hom.continuous).isCompact.image j.hom.continuous).isClosed.union
        ((hC.preimage q.hom.continuous).isCompact.image χ.hom.continuous).isClosed
    exact ⟨TopCat.ofHom ⟨F, hFc⟩, TopCat.ext hF₁, TopCat.ext hF₂⟩
  refine ⟨⟨w'⟩, ⟨PushoutCocone.IsColimit.mk w' (fun s => (key _ s.inl s.inr s.condition).choose)
    (fun s => (key _ s.inl s.inr s.condition).choose_spec.1)
    (fun s => (key _ s.inl s.inr s.condition).choose_spec.2) fun s f hf₁ hf₂ => ?_⟩⟩
  obtain ⟨hd₁, hd₂⟩ := (key _ s.inl s.inr s.condition).choose_spec
  refine TopCat.ext fun y => ?_
  rcases hs y with ⟨x, rfl⟩ | ⟨d, rfl⟩
  · exact (congrArg (fun f => f x) hf₁).trans (congrArg (fun f => f x) hd₁).symm
  · exact (congrArg (fun f => f d) hf₂).trans (congrArg (fun f => f d) hd₂).symm

/-! ### Models of subsets -/

variable {M : Type u} [TopologicalSpace M] {N B P : Set M}

/-- **A polygon complex model of a subset.** The subspace `N` of `M` has a polygon complex model
whose free boundary is `B ∩ N`. -/
def ModelOn (N B : Set M) : Prop := HasModel ↥N (Subtype.val ⁻¹' B)

theorem ModelOn.congr {N' B' : Set M} (h : ModelOn N B) (hN : N = N')
    (hB : ∀ x ∈ N, x ∈ B ↔ x ∈ B') : ModelOn N' B' := by
  subst hN
  have : (Subtype.val ⁻¹' B : Set N) = Subtype.val ⁻¹' B' := by ext x; exact hB x x.2
  rw [ModelOn, ← this]; exact h

theorem modelOn_empty (B : Set M) : ModelOn ∅ B :=
  singleHandleClosed_hasModel.of_isEmpty _ _

/-- The image of a model under a homeomorphism onto a subset. -/
theorem ModelOn.of_homeomorph {X : Type u} [TopologicalSpace X] {C : Set X} (h : HasModel X C)
    (e : X ≃ₜ ↥N) (hB : ∀ x, (e x : M) ∈ B ↔ x ∈ C) : ModelOn N B := by
  have := singleHandleClosed_hasModel.of_homeomorph X N e C h
  have hs : e '' C = Subtype.val ⁻¹' B := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (hB x).2 hx
    · intro hy
      exact ⟨e.symm y, (hB _).1 (by simpa using hy), by simp⟩
  rwa [hs] at this

variable [T2Space M]

/-- **Attaching a handle inside a Hausdorff space.** Let `N` be a compact subset with a model with
free boundary `B`, and let `ψ` be a continuous injection of a handle `𝔻 k × 𝔻 (2 - k)` that meets
`N` exactly in the attaching region, which is carried into `B`. Then the union of `N` and the
handle has a model, whose free boundary consists of the top of the handle and of the points of `B`
off the handle. -/
theorem ModelOn.handle (h : ModelOn N B) (hN : IsCompact N) {k : ℕ} (hk : k ≤ 2)
    (ψ : TopCat.disk.{u} k × TopCat.disk.{u} (2 - k) → M) (hψ : Continuous ψ) (hi : Injective ψ)
    (hψN : ∀ w, ψ w ∈ N ↔ w.1 ∈ range (TopCat.diskBoundaryInclusion.{u} k))
    (hψB : ∀ w, w.1 ∈ range (TopCat.diskBoundaryInclusion.{u} k) → ψ w ∈ B) {B' : Set M}
    (h₁ : ∀ w, ψ w ∈ B' ↔ w.2 ∈ range (TopCat.diskBoundaryInclusion.{u} (2 - k)))
    (h₂ : ∀ x ∈ N, x ∉ range ψ → (x ∈ B' ↔ x ∈ B)) : ModelOn (N ∪ range ψ) B' := by
  have : CompactSpace N := isCompact_iff_compactSpace.1 hN
  have : CompactSpace ↥(N ∪ range ψ) :=
    isCompact_iff_compactSpace.1 (hN.union (isCompact_range hψ))
  let a : TopCat.diskBoundary.{u} k × TopCat.disk.{u} (2 - k) → N := fun s =>
    ⟨ψ (TopCat.diskBoundaryInclusion k s.1, s.2), (hψN _).2 ⟨s.1, rfl⟩⟩
  have ha : Continuous a := Continuous.subtype_mk (hψ.comp
    (((TopCat.diskBoundaryInclusion.{u} k).hom.continuous.comp continuous_fst).prodMk
      continuous_snd)) _
  have hai : Injective a := fun s t hst => by
    have := hi (congrArg Subtype.val hst)
    have h₂ := congrArg Prod.snd this
    exact Prod.ext (incl_injective k (congrArg Prod.fst this)) h₂
  let α : TopCat.of (TopCat.diskBoundary.{u} k × TopCat.disk.{u} (2 - k)) ⟶ TopCat.of N :=
    TopCat.ofHom ⟨a, ha⟩
  let χ : TopCat.of (TopCat.disk.{u} k × TopCat.disk.{u} (2 - k)) ⟶ TopCat.of ↥(N ∪ range ψ) :=
    TopCat.ofHom ⟨fun w => ⟨ψ w, Or.inr ⟨w, rfl⟩⟩, hψ.subtype_mk _⟩
  let j : TopCat.of N ⟶ TopCat.of ↥(N ∪ range ψ) :=
    TopCat.ofHom ⟨fun x => ⟨x, Or.inl x.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hcomp : CompactSpace (TopCat.diskBoundary.{u} k) :=
    inferInstanceAs (CompactSpace (ULift _))
  refine singleHandleClosed_hasModel.of_isPushout N ↥(N ∪ range ψ) k hk (Subtype.val ⁻¹' B)
    (Subtype.val ⁻¹' B') α χ j ?_ ?_ ?_ ?_ ?_ h
  · refine isPushout_of_compact α _ j χ (fun s => rfl) ?_ ?_ ?_ ?_
    · intro x y hxy
      have h' := congrArg (fun z : ↥(N ∪ range ψ) => (z : M)) hxy
      exact Subtype.ext h'
    · intro x y hxy
      exact hi (congrArg Subtype.val hxy)
    · rintro ⟨y, hy | ⟨w, rfl⟩⟩
      · exact .inl ⟨⟨y, hy⟩, rfl⟩
      · exact .inr ⟨w, rfl⟩
    · intro x d hxd
      have hx : (x : M) = ψ d := congrArg Subtype.val hxd
      obtain ⟨b, hb⟩ := (hψN d).1 (hx ▸ x.2)
      have hd : (TopCat.diskBoundaryInclusion k b, d.2) = d := Prod.ext hb rfl
      refine ⟨(b, d.2), Subtype.ext ?_, hd⟩
      change ψ (TopCat.diskBoundaryInclusion k b, d.2) = x
      rw [hd, hx]
  · exact (ha.isClosedEmbedding hai)
  · intro s
    exact hψB _ ⟨s.1, rfl⟩
  · intro w; exact h₁ w
  · rintro x hx
    refine h₂ x x.2 ?_
    rintro ⟨w, hw⟩
    obtain ⟨b, hb⟩ := (hψN w).1 (hw ▸ x.2)
    refine hx ⟨(b, w.2), Subtype.ext ?_⟩
    change ψ (TopCat.diskBoundaryInclusion k b, w.2) = x
    rw [← hw]; congr 1; exact Prod.ext hb rfl

/-- **A disjoint disc.** The union of `N` and a closed disc disjoint from `N` has a model, with the
boundary circle of the disc as further free boundary. -/
theorem ModelOn.disc (h : ModelOn N B) (hN : IsCompact N) (hBN : B ⊆ N) (χ : Disk → M)
    (hχ : Continuous χ) (hi : Injective χ) (hd : Disjoint N (range χ)) :
    ModelOn (N ∪ range χ) (B ∪ χ '' {z | ‖(z : ℂ)‖ = 1}) := by
  let ψ : TopCat.disk.{u} 0 × TopCat.disk.{u} (2 - 0) → M := fun w => χ (diskTwo.symm w.2)
  have hr : range ψ = range χ := by
    ext x
    constructor
    · rintro ⟨w, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨(default, diskTwo z), congrArg χ (diskTwo.symm_apply_apply z)⟩
  have hnot : ∀ w, ψ w ∉ N := fun w hw => disjoint_left.1 hd hw ⟨_, rfl⟩
  rw [← hr]
  refine h.handle hN (Nat.zero_le 2) ψ (hχ.comp (diskTwo.symm.continuous.comp continuous_snd)) ?_
    ?_ ?_ ?_ ?_
  · intro v w hvw
    exact Prod.ext (Subsingleton.elim _ _) (diskTwo.symm.injective (hi hvw))
  · exact fun w => ⟨fun hw => absurd hw (hnot w), fun hw => absurd hw (not_mem_range_incl_zero _)⟩
  · exact fun w hw => absurd hw (not_mem_range_incl_zero _)
  · intro w
    have e : diskTwo.{u} (diskTwo.symm w.2) = w.2 := diskTwo.apply_symm_apply _
    constructor
    · rintro (hw | ⟨z, hz, hzw⟩)
      · exact absurd (hBN hw) (hnot w)
      · rw [hi hzw] at hz
        rw [← e]
        exact (mem_range_incl_diskTwo _).2 hz
    · intro hw
      rw [← e] at hw
      exact .inr ⟨_, (mem_range_incl_diskTwo _).1 hw, rfl⟩
  · intro x _ hx
    refine ⟨fun h' => h'.resolve_right ?_, Or.inl⟩
    rintro ⟨z, -, rfl⟩
    exact hx (hr ▸ ⟨z, rfl⟩)

/-- **Capping a circle.** The union of `N` and a closed disc that meets `N` exactly in its boundary
circle, contained in `B`, has a model, with free boundary the part of `B` off the disc. -/
theorem ModelOn.cap (h : ModelOn N B) (hN : IsCompact N) (χ : Disk → M)
    (hχ : Continuous χ) (hi : Injective χ) (hd : ∀ z, χ z ∈ N ↔ ‖(z : ℂ)‖ = 1)
    (hB : ∀ z : Disk, ‖(z : ℂ)‖ = 1 → χ z ∈ B) : ModelOn (N ∪ range χ) (B \ range χ) := by
  let ψ : TopCat.disk.{u} 2 × TopCat.disk.{u} (2 - 2) → M := fun w => χ (diskTwo.symm w.1)
  have hr : range ψ = range χ := by
    ext x
    constructor
    · rintro ⟨w, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨(diskTwo z, default), congrArg χ (diskTwo.symm_apply_apply z)⟩
  have hiff : ∀ w : TopCat.disk.{u} 2,
      w ∈ range (TopCat.diskBoundaryInclusion.{u} 2) ↔ ‖(diskTwo.symm w : ℂ)‖ = 1 := fun w => by
    conv_lhs => rw [← diskTwo.apply_symm_apply w]
    exact mem_range_incl_diskTwo _
  rw [← hr]
  refine h.handle hN le_rfl ψ (hχ.comp (diskTwo.symm.continuous.comp continuous_fst)) ?_
    ?_ ?_ ?_ ?_
  · intro v w hvw
    exact Prod.ext (diskTwo.symm.injective (hi hvw)) (Subsingleton.elim _ _)
  · exact fun w => (hd _).trans (hiff _).symm
  · exact fun w hw => hB _ ((hiff _).1 hw)
  · exact fun w => ⟨fun hw => absurd ⟨w, rfl⟩ hw.2,
      fun hw => absurd hw (not_mem_range_incl_zero _)⟩
  · exact fun x _ hx => ⟨fun h' => h'.1, fun h' => ⟨h', hx⟩⟩

/-- The square coordinates `[-1, 1]²` on `𝔻 1 × 𝔻 1`, scaled to a rectangle. -/
def rectCoord (x₀ x₁ y₀ y₁ : ℝ) (w : TopCat.disk.{u} 1 × TopCat.disk.{u} (2 - 1)) : ℝ × ℝ :=
  (x₀ + (x₁ - x₀) * ((c1 w.1 + 1) / 2), y₀ + (y₁ - y₀) * ((c1 (w.2 : TopCat.disk.{u} 1) + 1) / 2))

theorem rectCoord_mem {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁)
    (w : TopCat.disk.{u} 1 × TopCat.disk.{u} (2 - 1)) :
    rectCoord x₀ x₁ y₀ y₁ w ∈ Icc x₀ x₁ ×ˢ Icc y₀ y₁ := by
  have h1 := c1_mem w.1
  have h2 := c1_mem (w.2 : TopCat.disk.{u} 1)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [rectCoord]
  · nlinarith [h1.1]
  · nlinarith [h1.2]
  · nlinarith [h2.1]
  · nlinarith [h2.2]

theorem continuous_rectCoord (x₀ x₁ y₀ y₁ : ℝ) : Continuous (rectCoord.{u} x₀ x₁ y₀ y₁) := by
  have h1 : Continuous fun w : TopCat.disk.{u} 1 × TopCat.disk.{u} (2 - 1) => c1 w.1 :=
    continuous_c1.comp continuous_fst
  have h2 : Continuous fun w : TopCat.disk.{u} 1 × TopCat.disk.{u} (2 - 1) =>
      c1 (w.2 : TopCat.disk.{u} 1) := continuous_c1.comp continuous_snd
  unfold rectCoord
  exact (continuous_const.add (continuous_const.mul ((h1.add continuous_const).div_const _))).prodMk
    (continuous_const.add (continuous_const.mul ((h2.add continuous_const).div_const _)))

theorem rectCoord_injective {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁) :
    Injective (rectCoord.{u} x₀ x₁ y₀ y₁) := by
  intro v w h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [rectCoord] at h1 h2
  refine Prod.ext (c1_injective ?_) (c1_injective (a₁ := v.2) (a₂ := w.2) ?_)
  · have : (x₁ - x₀) * (c1 v.1 - c1 w.1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h <;> linarith
  · have : (y₁ - y₀) * (c1 (v.2 : TopCat.disk.{u} 1) - c1 (w.2 : TopCat.disk.{u} 1)) = 0 := by
      linarith
    rcases mul_eq_zero.1 this with h | h <;> linarith

theorem exists_rectCoord {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁) {p : ℝ × ℝ}
    (hp : p ∈ Icc x₀ x₁ ×ˢ Icc y₀ y₁) : ∃ w, rectCoord.{u} x₀ x₁ y₀ y₁ w = p := by
  have h1 : 0 < x₁ - x₀ := by linarith
  have h2 : 0 < y₁ - y₀ := by linarith
  obtain ⟨⟨a, b⟩, c, d⟩ := hp
  have e1 : 2 * ((p.1 - x₀) / (x₁ - x₀)) - 1 ∈ Icc (-1 : ℝ) 1 := by
    have : 0 ≤ (p.1 - x₀) / (x₁ - x₀) := div_nonneg (by linarith) h1.le
    have : (p.1 - x₀) / (x₁ - x₀) ≤ 1 := by rw [div_le_one h1]; linarith
    constructor <;> linarith
  have e2 : 2 * ((p.2 - y₀) / (y₁ - y₀)) - 1 ∈ Icc (-1 : ℝ) 1 := by
    have : 0 ≤ (p.2 - y₀) / (y₁ - y₀) := div_nonneg (by linarith) h2.le
    have : (p.2 - y₀) / (y₁ - y₀) ≤ 1 := by rw [div_le_one h2]; linarith
    constructor <;> linarith
  refine ⟨(dmk1 _ e1, dmk1 _ e2), Prod.ext ?_ ?_⟩
  · simp only [rectCoord]
    rw [c1_dmk1]; field_simp; ring
  · simp only [rectCoord]
    erw [c1_dmk1]; field_simp; ring

theorem rectCoord_fst_iff {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁)
    (w : TopCat.disk.{u} 1 × TopCat.disk.{u} (2 - 1)) :
    w.1 ∈ range (TopCat.diskBoundaryInclusion.{u} 1) ↔
      (rectCoord x₀ x₁ y₀ y₁ w).1 = x₀ ∨ (rectCoord x₀ x₁ y₀ y₁ w).1 = x₁ := by
  have h1 : 0 < x₁ - x₀ := by linarith
  rw [mem_range_incl_one, abs_eq zero_le_one, or_comm]
  simp only [rectCoord]
  constructor
  · rintro (h | h)
    · left; rw [h]; ring
    · right; rw [h]; ring
  · rintro (h | h)
    · left
      have : (x₁ - x₀) * (c1 w.1 + 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h <;> linarith
    · right
      have : (x₁ - x₀) * (c1 w.1 - 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h <;> linarith

theorem rectCoord_snd_iff {x₀ x₁ y₀ y₁ : ℝ} (hy : y₀ < y₁)
    (w : TopCat.disk.{u} 1 × TopCat.disk.{u} (2 - 1)) :
    w.2 ∈ range (TopCat.diskBoundaryInclusion.{u} (2 - 1)) ↔
      (rectCoord x₀ x₁ y₀ y₁ w).2 = y₀ ∨ (rectCoord x₀ x₁ y₀ y₁ w).2 = y₁ :=
  (rectCoord_fst_iff (y₀ := 0) (y₁ := 1) hy ((w.2 : TopCat.disk.{u} 1), (w.2 : _)))

/-- **Attaching a band.** The union of `N` and the image of a rectangle that meets `N` exactly in
the images of the two vertical sides, contained in `B`, has a model; its free boundary consists of
the part of `B` off the band and of the images of the two horizontal sides. -/
theorem ModelOn.band (h : ModelOn N B) (hN : IsCompact N) {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁)
    (hy : y₀ < y₁) (f : ℝ × ℝ → M) (hf : ContinuousOn f (Icc x₀ x₁ ×ˢ Icc y₀ y₁))
    (hi : InjOn f (Icc x₀ x₁ ×ˢ Icc y₀ y₁))
    (hd : ∀ p ∈ Icc x₀ x₁ ×ˢ Icc y₀ y₁, f p ∈ N ↔ p.1 = x₀ ∨ p.1 = x₁)
    (hB : ∀ p ∈ Icc x₀ x₁ ×ˢ Icc y₀ y₁, p.1 = x₀ ∨ p.1 = x₁ → f p ∈ B) :
    ModelOn (N ∪ f '' (Icc x₀ x₁ ×ˢ Icc y₀ y₁))
      (B \ f '' (Icc x₀ x₁ ×ˢ Icc y₀ y₁) ∪ f '' (Icc x₀ x₁ ×ˢ {y₀, y₁})) := by
  let ψ : TopCat.disk.{u} 1 × TopCat.disk.{u} (2 - 1) → M := fun w => f (rectCoord x₀ x₁ y₀ y₁ w)
  have hmem := rectCoord_mem.{u} hx hy
  have hr : range ψ = f '' (Icc x₀ x₁ ×ˢ Icc y₀ y₁) := by
    ext x
    constructor
    · rintro ⟨w, rfl⟩; exact ⟨_, hmem w, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨w, rfl⟩ := exists_rectCoord.{u} hx hy hp
      exact ⟨w, rfl⟩
  have hsub : (Icc x₀ x₁ ×ˢ {y₀, y₁} : Set (ℝ × ℝ)) ⊆ Icc x₀ x₁ ×ˢ Icc y₀ y₁ := by
    rintro ⟨a, b⟩ ⟨ha, rfl | rfl⟩
    · exact ⟨ha, le_rfl, hy.le⟩
    · exact ⟨ha, hy.le, le_rfl⟩
  rw [← hr]
  refine h.handle hN one_le_two ψ
    (hf.comp_continuous (continuous_rectCoord x₀ x₁ y₀ y₁) hmem) ?_ ?_ ?_ ?_ ?_
  · exact fun v w hvw => rectCoord_injective hx hy (hi (hmem v) (hmem w) hvw)
  · exact fun w => (hd _ (hmem w)).trans (rectCoord_fst_iff hx w).symm
  · exact fun w hw => hB _ (hmem w) ((rectCoord_fst_iff hx w).1 hw)
  · intro w
    rw [rectCoord_snd_iff (x₀ := x₀) (x₁ := x₁) hy w]
    constructor
    · rintro (hw | ⟨p, hp, hpw⟩)
      · exact absurd ⟨w, rfl⟩ hw.2
      · rw [← hi (hsub hp) (hmem w) hpw]; exact hp.2
    · exact fun hw => .inr ⟨_, ⟨(hmem w).1, hw⟩, rfl⟩
  · intro x _ hx'
    refine ⟨fun h' => ?_, fun h' => .inl ⟨h', hx'⟩⟩
    rcases h' with h' | ⟨p, hp, rfl⟩
    · exact h'.1
    · exact absurd (hr ▸ ⟨p, hsub hp, rfl⟩) hx'

end TopComb.Surface
