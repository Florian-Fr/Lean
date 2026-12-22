module

public import TopComb.GCW.OrbitDisk
public import TopComb.GCW.OpenCell

/-!
# The family of characteristic maps

The parameter space of an attachment is the topological sum of its homogeneous
spaces. The family of characteristic maps embeds the open disks as the complement
of the previous skeleton. Thickening that skeleton by an open collar has as
preimage the same collar in every disk.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Set Topology

namespace TopComb

namespace DiskFamily

/-- Open collar of the boundary in a family of disks. -/
def shell (T : Type) (n : ℕ) : Set (CubeDisk n × T) :=
  {p | (2 : ℝ)⁻¹ < ‖(p.1 : Fin n → ℝ)‖}

theorem boundary_subset_shell (T : Type) (n : ℕ) : boundary T n ⊆ shell T n :=
  fun _ h ↦ (show (2 : ℝ)⁻¹ < 1 by norm_num).trans_eq (Eq.symm h)

theorem isOpen_shell (T : Type) [TopologicalSpace T] (n : ℕ) : IsOpen (shell T n) :=
  isOpen_lt continuous_const (continuous_norm.comp (continuous_subtype_val.comp continuous_fst))

theorem isClosed_boundary (T : Type) [TopologicalSpace T] (n : ℕ) : IsClosed (boundary T n) :=
  isClosed_eq (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)) continuous_const

end DiskFamily

namespace GCellAttachment

open DiskFamily

variable {G X : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  {A B : Set X} {n : ℕ} (c : GCellAttachment.{0, 0, 0} G A B n)

/-- Labels of the disks, including the points of each homogeneous space. -/
abbrev Labels := Σ j, G ⧸ c.isotropy j

/-- The lower skeleton as a subset of the upper skeleton. -/
def previous (A B : Set X) : Set B := Subtype.val ⁻¹' A

variable [IsTopologicalGroup G] [ContinuousSMul G X]

/-- All the characteristic maps of a cell attachment assembled into one. -/
def chart : C(CubeDisk n × c.Labels, B) where
  toFun p := ⟨c.cellQuotMap p.2.1 (p.2.2, p.1), c.cellQuotMap_mem _ _⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_prod_sigma_iff.2
    exact fun j ↦ (c.continuous_cellQuotMap j).comp continuous_swap

theorem chart_mem_iff (p : CubeDisk n × c.Labels) :
    c.chart p ∈ previous A B ↔ p ∈ boundary c.Labels n := by
  obtain ⟨x, j, q⟩ := p
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  exact c.smul_charMap_mem_base_iff j g x

theorem chart_inj : InjOn c.chart (boundary c.Labels n)ᶜ := by
  rintro ⟨x, j, q⟩ hx ⟨y, k, r⟩ hy e
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective r
  obtain ⟨rfl, rfl, he⟩ := c.injective
    (x.norm_lt_one_or_eq_one.resolve_right hx)
    (y.norm_lt_one_or_eq_one.resolve_right hy)
    (show g • c.charMap j x = h • c.charMap k y from congrArg Subtype.val e)
  rw [QuotientGroup.eq.2 he]

theorem chart_surj : (previous A B)ᶜ ⊆ c.chart '' (boundary c.Labels n)ᶜ := by
  intro b hb
  obtain ⟨j, g, x, hx, he⟩ := c.exists_eq b.1 b.2 hb
  exact ⟨⟨x, j, g⟩, hx.ne, Subtype.ext he⟩

/-- Open sets can be tested on the family of disks and the preceding skeleton. -/
theorem isOpen_of_chart (hA : IsClosed A) (V : Set B)
    (ha : IsOpen (inclusion c.subset ⁻¹' V)) (hv : IsOpen (c.chart ⁻¹' V)) : IsOpen V := by
  apply (c.isQuotientMap_total hA).isOpen_preimage.mp
  rw [isOpen_sum_iff]
  refine ⟨ha, isOpen_sigma_iff.2 fun j ↦ ?_⟩
  let f : G × CubeDisk n → CubeDisk n × c.Labels :=
    fun p ↦ (p.2, ⟨j, (p.1 : G ⧸ c.isotropy j)⟩)
  have hf : Continuous f := continuous_snd.prodMk (continuous_sigmaMk.comp
    (QuotientGroup.continuous_mk.comp continuous_fst))
  exact hv.preimage hf

/-- The characteristic map of the open disks. -/
def interiorChart : C(↥(boundary c.Labels n)ᶜ, B) :=
  c.chart.comp ⟨Subtype.val, continuous_subtype_val⟩

theorem isOpenEmbedding_interiorChart (hA : IsClosed A) : IsOpenEmbedding c.interiorChart := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap c.interiorChart.continuous
    (fun x y e ↦ Subtype.ext (c.chart_inj x.2 y.2 e)) ?_
  intro V hV
  apply c.isOpen_of_chart hA
  · suffices inclusion c.subset ⁻¹' (c.interiorChart '' V) = ∅ by
      rw [this]
      exact isOpen_empty
    refine eq_empty_of_forall_notMem fun a ⟨x, _, he⟩ ↦ x.2 ((c.chart_mem_iff _).1 ?_)
    change c.interiorChart x ∈ previous A B
    rw [he]
    exact a.2
  · have he : c.chart ⁻¹' (c.interiorChart '' V) = Subtype.val '' V := by
      ext p
      refine ⟨fun ⟨x, hx, he⟩ ↦ ⟨x, hx, ?_⟩, fun ⟨x, hx, he⟩ ↦
        ⟨x, hx, congrArg c.chart he⟩⟩
      apply c.chart_inj x.2 _ he
      intro hp
      have hb := (c.chart_mem_iff p).2 hp
      rw [← he] at hb
      exact x.2 ((c.chart_mem_iff x.val).1 hb)
    rw [he]
    exact (isClosed_boundary _ _).isOpen_compl.isOpenMap_subtype_val _ hV

/-- The preceding skeleton together with the open collars. -/
def collar : Set B := previous A B ∪ c.chart '' shell c.Labels n

theorem chart_collar (p : CubeDisk n × c.Labels) :
    c.chart p ∈ c.collar ↔ p ∈ shell c.Labels n := by
  refine ⟨fun h ↦ ?_, fun h ↦ .inr ⟨p, h, rfl⟩⟩
  by_cases hb : p ∈ boundary c.Labels n
  · exact boundary_subset_shell _ _ hb
  rcases h with h | ⟨q, hq, he⟩
  · exact (hb ((c.chart_mem_iff p).1 h)).elim
  have hn : q ∉ boundary c.Labels n := by
    rw [← c.chart_mem_iff, he, c.chart_mem_iff]
    exact hb
  exact c.chart_inj hn hb he ▸ hq

theorem isOpen_collar (hA : IsClosed A) : IsOpen c.collar := by
  apply c.isOpen_of_chart hA
  · have he : inclusion c.subset ⁻¹' c.collar = univ :=
      eq_univ_of_forall fun a ↦ .inl a.2
    rw [he]
    exact isOpen_univ
  · rw [show c.chart ⁻¹' c.collar = shell c.Labels n from Set.ext c.chart_collar]
    exact isOpen_shell _ _

end GCellAttachment

end TopComb
