module

public import TopComb.Mackey.OrdinaryTheory.DiskFamilies
public import TopComb.GCW.OrbitAttachment
public import TopComb.GCW.Basic

/-!
# Equivariant cell attachments in excisive classes

Let `B` be obtained from the closed invariant subset `A` of a `Γ`-space `X` by attaching
equivariant `n`-cells `Γ/H_j × Dⁿ` (T. tom Dieck, *Transformation Groups*, de Gruyter 1987,
II(1.3)), let `G` be a (discrete) group acting on `X` through a homomorphism `ρ : G → Γ`, and let
`𝒬` be a class of pairs of `G`-spaces closed under homotopy equivalence, excision and exact
sequences (`TopComb.ExcisiveClass`). If the class contains the `G`-space `∐_j Γ/H_j`, then it
contains the pair `(B, A)` (`ExcisiveClass.cellAttachment`). By induction over the skeleta, the
class contains a finite-dimensional relative `Γ`-complex `(C, D)` if it contains `∐_j Γ/H_j` for
the cells of each dimension (`ExcisiveClass.relGCWComplex`).

The proof replaces `A` by its union with open collars in the cells, removes `A` by excision, and
uses `ExcisiveClass.prod_ball_shell` for the remaining family of open disks and shells.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology unitInterval Metric

namespace TopComb

universe u

namespace CellPairs

variable {Γ X : Type u} [Group Γ] [TopologicalSpace Γ] [TopologicalSpace X] [MulAction Γ X]
  {A B : Set X} {n : ℕ} (c : GCellAttachment.{u, u, u} Γ A B n)

/-- The space `∐_j Γ/H_j` of the labels of the cells. -/
abbrev Labels : Type u := Σ j, Γ ⧸ c.isotropy j

variable {G : Type u} [Group G] (ρ : G →* Γ)

/-- The action of `G` on `∐_j Γ/H_j` through `ρ : G → Γ`. -/
abbrev labelsAction : MulAction G (Labels c) where
  smul g q := ⟨q.1, ρ g • q.2⟩
  one_smul q := Sigma.ext rfl (heq_of_eq (by
    change ρ 1 • q.2 = q.2
    rw [map_one, one_smul]))
  mul_smul g h q := Sigma.ext rfl (heq_of_eq (by
    change ρ (g * h) • q.2 = ρ g • ρ h • q.2
    rw [map_mul, mul_smul]))

variable [IsTopologicalGroup Γ]

omit [TopologicalSpace X] [MulAction Γ X] in
theorem continuousConstSMul_labels {X : Type u} [TopologicalSpace X] [MulAction Γ X] {A B : Set X}
    (c : GCellAttachment.{u, u, u} Γ A B n) :
    letI := labelsAction c ρ
    ContinuousConstSMul G (Labels c) :=
  letI := labelsAction c ρ
  ⟨fun g => continuous_sigma fun j =>
    continuous_sigmaMk.comp (continuous_const_smul (ρ g) : Continuous fun q : Γ ⧸ c.isotropy j =>
      ρ g • q)⟩

/-- **The pair `(∐_j Γ/H_j, ∅)`** as a `G`-space. -/
def labelsPair : GSpacePair G :=
  letI := labelsAction c ρ
  haveI := continuousConstSMul_labels ρ c
  GSpacePair.ofSets (univ : Set (Labels c)) ∅ (fun _ _ _ => trivial) fun _ _ hx => hx.elim

variable [ContinuousSMul Γ X]

/-- All characteristic maps of a cell attachment as one map. -/
def chart : C(CubeDisk n × Labels c, B) where
  toFun p := ⟨c.cellQuotMap p.2.1 (p.2.2, p.1), c.cellQuotMap_mem _ _⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_prod_sigma_iff.2
    exact fun j => (c.continuous_cellQuotMap j).comp continuous_swap

theorem chart_mem_iff (p : CubeDisk n × Labels c) :
    (chart c p).1 ∈ A ↔ ‖(p.1 : Fin n → ℝ)‖ = 1 := by
  obtain ⟨x, j, q⟩ := p
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  exact c.smul_charMap_mem_base_iff j g x

theorem chart_inj {p q : CubeDisk n × Labels c} (hp : ‖(p.1 : Fin n → ℝ)‖ < 1)
    (hq : ‖(q.1 : Fin n → ℝ)‖ < 1) (h : chart c p = chart c q) : p = q := by
  obtain ⟨x, j, a⟩ := p
  obtain ⟨y, k, b⟩ := q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective b
  obtain ⟨rfl, rfl, he⟩ := c.injective hp hq
    (show g • c.charMap j x = g' • c.charMap k y from congrArg Subtype.val h)
  rw [QuotientGroup.eq.2 he]

theorem chart_surj (b : B) (hb : b.1 ∉ A) :
    ∃ p : CubeDisk n × Labels c, ‖(p.1 : Fin n → ℝ)‖ < 1 ∧ chart c p = b := by
  obtain ⟨j, g, x, hx, he⟩ := c.exists_eq b.1 b.2 hb
  exact ⟨⟨x, j, g⟩, hx, Subtype.ext he⟩

theorem isOpen_of_chart (hA : IsClosed A) (V : Set B)
    (ha : IsOpen (inclusion c.subset ⁻¹' V)) (hv : IsOpen (chart c ⁻¹' V)) : IsOpen V := by
  apply (c.isQuotientMap_total hA).isOpen_preimage.mp
  rw [isOpen_sum_iff]
  refine ⟨ha, isOpen_sigma_iff.2 fun j => ?_⟩
  let f : Γ × CubeDisk n → CubeDisk n × Labels c :=
    fun p => (p.2, ⟨j, (p.1 : Γ ⧸ c.isotropy j)⟩)
  have hf : Continuous f := continuous_snd.prodMk (continuous_sigmaMk.comp
    (QuotientGroup.continuous_mk.comp continuous_fst))
  exact hv.preimage hf

theorem isOpen_norm_lt (T : Type u) [TopologicalSpace T] (n : ℕ) :
    IsOpen {p : CubeDisk n × T | ‖(p.1 : Fin n → ℝ)‖ < 1} :=
  isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)) continuous_const

/-- The characteristic map of the open disks is an open embedding into `B`. -/
theorem isOpen_image_chart (hA : IsClosed A) {V : Set (CubeDisk n × Labels c)} (hV : IsOpen V)
    (h1 : ∀ p ∈ V, ‖(p.1 : Fin n → ℝ)‖ < 1) : IsOpen (chart c '' V) := by
  apply isOpen_of_chart c hA
  · convert isOpen_empty
    refine eq_empty_of_forall_notMem fun a ⟨p, hp, he⟩ => (h1 p hp).ne ((chart_mem_iff c p).1 ?_)
    rw [he]
    exact a.2
  · convert hV
    ext p
    refine ⟨fun ⟨q, hq, he⟩ => ?_, fun hp => ⟨p, hp, rfl⟩⟩
    have hp : ‖(p.1 : Fin n → ℝ)‖ < 1 := by
      refine (p.1.norm_lt_one_or_eq_one).resolve_right fun h => (h1 q hq).ne ?_
      rw [← chart_mem_iff c, he, chart_mem_iff]
      exact h
    exact chart_inj c (h1 q hq) hp he ▸ hq

/-- The union of `A` with the open collars of the cells. -/
def collar : Set X := A ∪ Subtype.val '' (chart c '' {p | 2⁻¹ < ‖(p.1 : Fin n → ℝ)‖})

theorem chart_mem_collar (p : CubeDisk n × Labels c) :
    (chart c p).1 ∈ collar c ↔ 2⁻¹ < ‖(p.1 : Fin n → ℝ)‖ := by
  refine ⟨fun h => ?_, fun h => .inr ⟨_, ⟨p, h, rfl⟩, rfl⟩⟩
  rcases p.1.norm_lt_one_or_eq_one with hp | hp
  · rcases h with h | ⟨_, ⟨q, hq, rfl⟩, he⟩
    · rw [(chart_mem_iff c p).1 h]
      norm_num
    · have he' : chart c q = chart c p := Subtype.ext he
      have hq1 : ‖(q.1 : Fin n → ℝ)‖ < 1 :=
        (q.1.norm_lt_one_or_eq_one).resolve_right fun h' => hp.ne (by
          rwa [← chart_mem_iff c, he', chart_mem_iff] at h')
      exact chart_inj c hq1 hp he' ▸ hq
  · rw [hp]
    norm_num

theorem collar_subset : collar c ⊆ B :=
  union_subset c.subset (by rintro _ ⟨b, -, rfl⟩; exact b.2)

theorem isOpen_collar (hA : IsClosed A) : IsOpen {b : B | b.1 ∈ collar c} := by
  apply isOpen_of_chart c hA
  · convert isOpen_univ
    exact eq_univ_of_forall fun a => .inl a.2
  · rw [show chart c ⁻¹' {b | b.1 ∈ collar c} = {p | 2⁻¹ < ‖(p.1 : Fin n → ℝ)‖} from
      Set.ext (chart_mem_collar c)]
    exact isOpen_lt continuous_const (continuous_norm.comp
      (continuous_subtype_val.comp continuous_fst))

theorem chart_smul (g : Γ) (x : CubeDisk n) (j : c.ι) (q : Γ ⧸ c.isotropy j) :
    (chart c (x, ⟨j, g • q⟩)).1 = g • (chart c (x, ⟨j, q⟩)).1 :=
  (c.smul_cellQuotMap j g (q, x)).symm

theorem smul_mem_collar (g : Γ) {x : X} (hx : x ∈ collar c) : g • x ∈ collar c := by
  rcases hx with hx | ⟨_, ⟨⟨x, j, q⟩, hp, rfl⟩, rfl⟩
  · exact .inl (c.smul_mem_base g x hx)
  · rw [← chart_smul]
    exact (chart_mem_collar c _).2 hp

/-- The equivariant deformation of the collar into `A`, over the radial deformations of the
disks. -/
theorem exists_deformation (hA : IsClosed A) :
    ∃ F : I × X → X, ContinuousOn F (univ ×ˢ B) ∧ (∀ b ∈ B, F (0, b) = b) ∧
      (∀ (g : Γ) t, ∀ b ∈ B, F (t, g • b) = g • F (t, b)) ∧ (∀ t, ∀ a ∈ A, F (t, a) = a) ∧
      (∀ t, ∀ b ∈ collar c, F (t, b) ∈ collar c) ∧ ∀ b ∈ collar c, F (1, b) ∈ A := by
  obtain ⟨F, hF, hFG, hfix, hcell⟩ := c.exists_extend_prod hA (W := I) (fun p => p.2)
    continuous_snd.continuousOn (fun _ _ _ _ => rfl)
    (fun j => (c.charMap j).comp (DiskFamily.push n))
    (fun j g hg p => c.smul_charMap j g hg _) (fun j t x hx =>
      congrArg (c.charMap j) (DiskFamily.push_fixed t x hx))
  have hd (t : I) (p : CubeDisk n × Labels c) :
      F (t, (chart c p).1) = (chart c (DiskFamily.push n (t, p.1), p.2)).1 := by
    obtain ⟨x, j, q⟩ := p
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact hcell j t g x
  refine ⟨F, hF, fun b hb => ?_, hFG, hfix, ?_, ?_⟩
  · by_cases ha : b ∈ A
    · exact hfix 0 b ha
    · obtain ⟨p, -, hp⟩ := chart_surj c ⟨b, hb⟩ ha
      rw [show b = (chart c p).1 from (congrArg Subtype.val hp).symm, hd, DiskFamily.push_zero]
  · rintro t _ (hb | ⟨_, ⟨p, hp, rfl⟩, rfl⟩)
    · rw [hfix t _ hb]
      exact .inl hb
    · rw [hd, chart_mem_collar]
      exact DiskFamily.push_shell t _ hp
  · rintro _ (hb | ⟨_, ⟨p, hp, rfl⟩, rfl⟩)
    · rwa [hfix 1 _ hb]
    · rw [hd, chart_mem_iff]
      exact DiskFamily.push_one _ hp

/-- The homeomorphism from the family of open disks to `B ∖ A`. -/
def openDiskHomeomorph (hA : IsClosed A) :
    ↥(TrivialProd.cyl (Labels c) {x : Fin n → ℝ | ‖x‖ < 1}) ≃ₜ ↥(B \ A) :=
  let f : ↥(TrivialProd.cyl (Labels c) {x : Fin n → ℝ | ‖x‖ < 1}) → CubeDisk n × Labels c :=
    fun p => (⟨p.1.2, mem_closedBall_zero_iff.2 (le_of_lt p.2)⟩, p.1.1)
  have hf : IsOpenEmbedding f := by
    refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
    · exact ((TrivialProd.continuous_snd.comp continuous_subtype_val).subtype_mk _).prodMk
        (TrivialProd.continuous_fst.comp continuous_subtype_val)
    · intro p q h
      exact Subtype.ext (Prod.ext (congrArg Prod.snd h) (congrArg (fun z => z.1.1) h))
    · intro V hV
      obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hV
      convert (hW.preimage (TrivialProd.continuous_mk continuous_snd
        (continuous_subtype_val.comp continuous_fst) : Continuous fun p : CubeDisk n × Labels c =>
          ((p.2, p.1.1) : TrivialProd (Labels c) (Fin n → ℝ)))).inter
        (isOpen_norm_lt (Labels c) n)
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨hq, q.2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨(p.2, p.1.1), h2⟩, h1, rfl⟩
  let e : ↥(TrivialProd.cyl (Labels c) {x : Fin n → ℝ | ‖x‖ < 1}) → ↥(B \ A) := fun p =>
    ⟨(chart c (f p)).1, (chart c (f p)).2, fun h => (ne_of_lt p.2) ((chart_mem_iff c _).1 h)⟩
  Equiv.toHomeomorphOfContinuousOpen
    (Equiv.ofBijective e ⟨fun p q h => hf.injective (chart_inj c p.2 q.2
        (Subtype.ext (congrArg (fun z : ↥(B \ A) => (z : X)) h))), fun b => by
      obtain ⟨p, hp, he⟩ := chart_surj c ⟨b.1, b.2.1⟩ b.2.2
      exact ⟨⟨(p.2, p.1.1), hp⟩, Subtype.ext
        (show (chart c p).1 = b.1 from congrArg Subtype.val he)⟩⟩)
    ((continuous_subtype_val.comp ((chart c).continuous.comp hf.continuous)).subtype_mk _)
    (fun V hV => by
      have h1 := isOpen_image_chart c hA (hf.isOpenMap V hV) (by rintro _ ⟨q, -, rfl⟩; exact q.2)
      convert h1.preimage (continuous_inclusion (sdiff_subset : B \ A ⊆ B))
      ext b
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨f q, ⟨q, hq, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨q, hq, rfl⟩, he⟩
        exact ⟨q, hq, Subtype.ext (congrArg (fun z : B => (z : X)) he)⟩)

theorem openDiskHomeomorph_apply (hA : IsClosed A)
    (p : ↥(TrivialProd.cyl (Labels c) {x : Fin n → ℝ | ‖x‖ < 1})) :
    (openDiskHomeomorph c hA p).1 =
      (chart c (⟨p.1.2, mem_closedBall_zero_iff.2 (le_of_lt p.2)⟩, p.1.1)).1 :=
  rfl

end CellPairs

namespace ExcisiveClass

open GSpacePair CellPairs

variable {G Γ X : Type u} [Group G] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [TopologicalSpace X] [MulAction Γ X] [ContinuousSMul Γ X] [MulAction G X]
  [ContinuousConstSMul G X] (ρ : G →* Γ) (hρ : ∀ (g : G) (x : X), ρ g • x = g • x)
  {𝒬 : GSpacePair G → Prop} (h𝒬 : ExcisiveClass 𝒬)

include h𝒬 hρ

/-- **Attaching equivariant cells.** If a class closed under homotopy equivalence, excision and
exact sequences contains the `G`-space `∐_j Γ/H_j`, then it contains the pair `(B, A)` for a space
`B` obtained from the closed subspace `A` by attaching the cells `Γ/H_j × Dⁿ`. -/
theorem cellAttachment {A B : Set X} {n : ℕ} (c : GCellAttachment.{u, u, u} Γ A B n)
    (hA : IsClosed A) (hB : ∀ (g : G), ∀ x ∈ B, g • x ∈ B) (hAG : ∀ (g : G), ∀ x ∈ A, g • x ∈ A)
    (hL : 𝒬 (labelsPair c ρ)) : 𝒬 (ofSets B A hB hAG) := by
  have hC : ∀ (g : G), ∀ x ∈ collar c, g • x ∈ collar c := fun g x hx => by
    rw [← hρ]
    exact smul_mem_collar c _ hx
  obtain ⟨F, hF, h0, hFG, hfix, hm, h1⟩ := exists_deformation c hA
  have hCB : collar c ⊆ B := collar_subset c
  have hcollar : 𝒬 (ofSets (collar c) A hC hAG) := by
    refine (h𝒬.iff_of_deform (V := A) (hV := hAG) subset_union_left
      (fun p => F (p.1, p.2.1)) ?_ (fun x => h0 _ (hCB x.2)) (fun t g x => ?_)
      (fun t x => hm t _ x.2) (fun t x hx => ?_) (fun t x hx => ?_) fun x => h1 _ x.2).1
      (h𝒬.of_subset Subset.rfl)
    · exact (continuousOn_univ_prod_iff.1 hF).comp
        (continuous_fst.prodMk ((continuous_inclusion hCB).comp continuous_snd))
    · change F (t, g • x.1) = g • F (t, x.1)
      rw [← hρ, ← hρ, hFG _ _ _ (hCB x.2)]
    · rwa [hfix t _ hx]
    · rwa [hfix t _ hx]
  refine h𝒬.triple_sets subset_union_left hCB hcollar ?_
  let P := ofSets B (collar c) hB hC
  let A' : Set P.carrier := {x | x.1 ∈ A}
  have hA' : ∀ (g : G), ∀ x ∈ A', g • x ∈ A' := fun g x hx => hAG g x.1 hx
  refine (h𝒬.excision P A' hA' ?_).1 ?_
  · have h2 : IsClosed A' := hA.preimage continuous_subtype_val
    have h3 : IsOpen P.sub := isOpen_collar c hA
    rw [h2.closure_eq, h3.interior_eq]
    exact fun x hx => .inl hx
  let _ := labelsAction c ρ
  have _ := continuousConstSMul_labels ρ c
  have key := h𝒬.prod_ball_shell (Z := Labels c) hL n
  have hD : ∀ (g : G), ∀ x ∈ B \ A, g • x ∈ B \ A := fun g x hx =>
    ⟨hB g x hx.1, fun h => hx.2 (by simpa using hAG g⁻¹ _ h)⟩
  have h4 : 𝒬 (ofSets (B \ A) (collar c) hD hC) := by
    refine (h𝒬.iff_of_homeomorph (openDiskHomeomorph c hA) (fun g p => ?_) fun p => ?_).1 key
    · rw [← hρ]
      exact chart_smul c (ρ g) _ _ _
    · exact (chart_mem_collar c (⟨p.1.2, mem_closedBall_zero_iff.2 (le_of_lt p.2)⟩, p.1.1)).symm
  refine (h𝒬.iff_of_iso ?_).1 h4
  exact
    { hom := ⟨⟨fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩,
          (continuous_subtype_val.subtype_mk _).subtype_mk _⟩, fun _ _ => rfl, fun hx => hx⟩
      inv := ⟨⟨fun x => ⟨x.1.1, x.1.2, x.2⟩, continuous_induced_rng.2 (Continuous.comp
          (g := (Subtype.val : B → X)) continuous_subtype_val
          (continuous_subtype_val (X := B)))⟩, fun _ _ => rfl, fun hx => hx⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }

/-- **Finite-dimensional relative complexes.** If a class closed under homotopy equivalence,
excision and exact sequences contains the `G`-spaces `∐_j Γ/H_j` for the cells of each dimension
`< N` of the relative `Γ`-complex `(C, D)`, then it contains the pairs `(X_{N-1}, D)`. -/
theorem skeletonLT {C D : Set X} (K : RelGCWComplex Γ C D) (N : ℕ)
    (hK : ∀ (g : G), ∀ x ∈ K.skeletonLT N, g • x ∈ K.skeletonLT N)
    (hD : ∀ (g : G), ∀ x ∈ D, g • x ∈ D)
    (hL : ∀ n < N, 𝒬 (labelsPair (K.cells n) ρ)) : 𝒬 (ofSets (K.skeletonLT N) D hK hD) := by
  induction N with
  | zero => exact h𝒬.of_subset K.skeletonLT_zero.subset
  | succ N ih =>
    have hK' : ∀ (g : G), ∀ x ∈ K.skeletonLT N, g • x ∈ K.skeletonLT N := fun g x hx => by
      rw [← hρ]
      exact K.smul_mem_skeletonLT _ hx
    exact h𝒬.triple_sets (K.base_subset_skeletonLT N) (K.skeletonLT_subset_succ N)
      (ih hK' fun n hn => hL n (hn.trans (Nat.lt_succ_self N)))
      (h𝒬.cellAttachment ρ hρ (K.cells N) (K.isClosed_skeletonLT N) hK hK'
        (hL N (Nat.lt_succ_self N)))

end ExcisiveClass

end TopComb
