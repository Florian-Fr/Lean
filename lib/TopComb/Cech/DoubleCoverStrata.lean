module

public import TopComb.Cech.DoubleCoverSimplyConnected
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

/-!
# Removing closed sets that are locally conical along linear subspaces

Let `C ⊆ M` be closed and let `κ : M → ℕ`. Suppose that every point `z` of `M` has arbitrarily
small charts `e : E → M`, `E` a finite-dimensional real vector space, and a linear subspace `F`,
such that `κ` is smaller than `κ(z)` at the points of the chart off `F`, and, if `z ∈ C`, the
points of `F` lie in `C` and `F` has codimension at least `k` (`Cech.ConicalCharts`).

* `Cech.ConicalCharts.exists_isConnected`: for `k = 2`, every point has arbitrarily small open
  neighbourhoods `V` with `V − C` connected; so `W − C` is connected for a connected open `W`
  (`Cech.ConicalCharts.isPreconnected_diff`).
* `Cech.ConicalCharts.exists_trivialDoubleCoversOn`: for `k = 3`, one can take `V − C` to have only
  trivial double covers as well; so `W − C` has only trivial double covers if this holds for the
  open set `W` (`Cech.ConicalCharts.trivialDoubleCoversOn_diff`).

Both are proved by induction on `κ`: near `z ∈ C` the set `V − C` is contained in `V − F`, which is
connected, respectively has only trivial double covers, and the points of `V − F` have smaller
`κ`.
-/

noncomputable section

open Set Filter Topology Module

namespace TopComb.Cech

variable {M : Type*} [TopologicalSpace M]

/-- **Connectedness off a closed set from local connectedness**: let `O ⊆ W` be open sets, `W`
preconnected, and let every point of `W` have an open neighbourhood `V` inside any given one with
`V ∩ O` connected. Then `O` is preconnected. -/
theorem isPreconnected_of_extension {O W : Set M} (hW : IsPreconnected W) (hOW : O ⊆ W)
    (hloc : ∀ x ∈ W, ∀ N ∈ 𝓝 x, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ N ∧ IsConnected (V ∩ O)) :
    IsPreconnected O := by
  intro A B hA hB hAB ⟨a, haO, haA⟩ ⟨b, hbO, hbB⟩
  by_contra hne
  have hdis : ∀ x ∈ O, x ∈ A → x ∈ B → False := fun x h1 h2 h3 => hne ⟨x, h1, h2, h3⟩
  let ext := fun A : Set M => {x | ∀ᶠ y in 𝓝 x, y ∈ O → y ∈ A}
  have hext : ∀ A, IsOpen (ext A) := fun A => isOpen_setOfPred_eventually_nhds
  have hcov : W ⊆ ext A ∪ ext B := fun x hx => by
    obtain ⟨V, hVo, hxV, -, hV⟩ := hloc x hx univ univ_mem
    by_cases hVB : (V ∩ O ∩ B).Nonempty
    · refine Or.inr ?_
      filter_upwards [hVo.mem_nhds hxV] with y hy hyO
      refine (hAB hyO).resolve_left fun hyA => ?_
      obtain ⟨w, ⟨-, hwO⟩, hwA, hwB⟩ := hV.isPreconnected _ _ hA hB (inter_subset_right.trans hAB)
        ⟨y, ⟨hy, hyO⟩, hyA⟩ hVB
      exact hdis w hwO hwA hwB
    · refine Or.inl ?_
      filter_upwards [hVo.mem_nhds hxV] with y hy hyO
      exact (hAB hyO).resolve_right fun hyB => hVB ⟨y, ⟨hy, hyO⟩, hyB⟩
  obtain ⟨x, hxW, hxA, hxB⟩ := hW _ _ (hext A) (hext B) hcov
    ⟨a, hOW haO, by filter_upwards [hA.mem_nhds haA] with y hy _ using hy⟩
    ⟨b, hOW hbO, by filter_upwards [hB.mem_nhds hbB] with y hy _ using hy⟩
  obtain ⟨V, -, -, hVN, ⟨y, hyV, hyO⟩, -⟩ := hloc x hxW _ (hxA.and hxB)
  exact hdis y hyO ((hVN hyV).1 hyO) ((hVN hyV).2 hyO)

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Charts in which a set is conical along linear subspaces of codimension at least `k`**: every
point `z` has arbitrarily small charts `e : E → M` with a linear subspace `F ⊆ E` such that `κ` is
smaller than `κ(z)` off `F` and, if `z ∈ C`, the points of `F` lie in `C` and `F` has codimension
at least `k`. -/
def ConicalCharts (κ : M → ℕ) (C : Set M) (k : ℕ) : Prop :=
  ∀ z, ∀ N ∈ 𝓝 z, ∃ (e : E → M) (F : Submodule ℝ E), IsOpenEmbedding e ∧ e 0 = z ∧ range e ⊆ N ∧
    (z ∈ C → (∀ a ∈ F, e a ∈ C) ∧ finrank ℝ F + k ≤ finrank ℝ E) ∧ ∀ p ∉ F, κ (e p) < κ z

variable {E} {κ : M → ℕ} {C : Set M} {k : ℕ}

theorem ConicalCharts.mono (h : ConicalCharts E κ C k) {k' : ℕ} (hk : k' ≤ k) :
    ConicalCharts E κ C k' := fun z N hN => by
  obtain ⟨e, F, h1, h2, h3, h4, h5⟩ := h z N hN
  exact ⟨e, F, h1, h2, h3, fun hz => ⟨(h4 hz).1, by have := (h4 hz).2; omega⟩, h5⟩

variable [FiniteDimensional ℝ E]

/-- The complement of a linear subspace of codimension at least two is connected. -/
theorem isConnected_compl_submodule {F : Submodule ℝ E} (hF : finrank ℝ F + 2 ≤ finrank ℝ E) :
    IsConnected ((F : Set E)ᶜ) := by
  refine isConnected_compl_of_one_lt_codim ?_
  have := Submodule.finrank_quotient_add_finrank F
  rw [← Module.finrank_eq_rank]
  exact_mod_cast (by omega : 1 < finrank ℝ (E ⧸ F))

/-- **Small open sets stay connected** after the removal of a closed set that is conical along
linear subspaces of codimension at least two. -/
theorem ConicalCharts.exists_isConnected (h : ConicalCharts E κ C 2) (hC : IsClosed C) (z : M)
    {N : Set M} (hN : N ∈ 𝓝 z) :
    ∃ V, IsOpen V ∧ z ∈ V ∧ V ⊆ N ∧ IsConnected (V ∩ Cᶜ) := by
  induction hk : κ z using Nat.strong_induction_on generalizing z N with
  | _ k ih =>
  by_cases hz : z ∈ C
  · obtain ⟨e, F, he, h0, hr, hF, hκ⟩ := h z N hN
    obtain ⟨hFC, hFd⟩ := hF hz
    refine ⟨range e, he.isOpen_range, ⟨0, h0⟩, hr, ?_⟩
    have hsub : range e ∩ Cᶜ ⊆ e '' (F : Set E)ᶜ := by
      rintro _ ⟨⟨p, rfl⟩, hp⟩
      exact ⟨p, fun hpF => hp (hFC p hpF), rfl⟩
    have hloc : ∀ x ∈ e '' (F : Set E)ᶜ, ∀ N ∈ 𝓝 x, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ N ∧
        IsConnected (V ∩ (range e ∩ Cᶜ)) := by
      rintro _ ⟨p, hp, rfl⟩ N' hN'
      obtain ⟨V, hV, hpV, hVN, hVc⟩ := ih _ (hk ▸ hκ p hp) (e p)
        (inter_mem hN' (he.isOpen_range.mem_nhds ⟨p, rfl⟩)) rfl
      refine ⟨V, hV, hpV, hVN.trans inter_subset_left, ?_⟩
      rwa [← inter_assoc, inter_eq_left.2 (hVN.trans inter_subset_right)]
    have hconn := isConnected_compl_submodule hFd
    refine ⟨?_, isPreconnected_of_extension
      (hconn.isPreconnected.image e he.continuous.continuousOn) hsub hloc⟩
    obtain ⟨p, hp⟩ := hconn.nonempty
    obtain ⟨V, -, -, -, hV⟩ := hloc _ ⟨p, hp, rfl⟩ univ univ_mem
    exact hV.nonempty.mono inter_subset_right
  · obtain ⟨e, F, he, h0, hr, -, -⟩ := h z (N ∩ Cᶜ) (inter_mem hN (hC.isOpen_compl.mem_nhds hz))
    refine ⟨range e, he.isOpen_range, ⟨0, h0⟩, hr.trans inter_subset_left, ?_⟩
    rw [inter_eq_left.2 (hr.trans inter_subset_right)]
    exact isConnected_range he.continuous

/-- **Small open sets have only trivial double covers** after the removal of a closed set that is
conical along linear subspaces of codimension at least three. -/
theorem ConicalCharts.exists_trivialDoubleCoversOn (h : ConicalCharts E κ C 3) (hC : IsClosed C)
    (z : M) {N : Set M} (hN : N ∈ 𝓝 z) :
    ∃ V, IsOpen V ∧ z ∈ V ∧ V ⊆ N ∧ IsConnected (V ∩ Cᶜ) ∧ TrivialDoubleCoversOn (V ∩ Cᶜ) := by
  induction hk : κ z using Nat.strong_induction_on generalizing z N with
  | _ k ih =>
  by_cases hz : z ∈ C
  · obtain ⟨e, F, he, h0, hr, hF, hκ⟩ := h z N hN
    obtain ⟨hFC, hFd⟩ := hF hz
    refine ⟨range e, he.isOpen_range, ⟨0, h0⟩, hr, ?_⟩
    have hFo : IsOpen ((F : Set E)ᶜ) := F.isClosed_of_finiteDimensional.isOpen_compl
    have hsub : range e ∩ Cᶜ ⊆ e '' (F : Set E)ᶜ := by
      rintro _ ⟨⟨p, rfl⟩, hp⟩
      exact ⟨p, fun hpF => hp (hFC p hpF), rfl⟩
    have hloc : ∀ x ∈ e '' (F : Set E)ᶜ, ∀ N ∈ 𝓝 x, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ N ∧
        IsConnected (V ∩ (range e ∩ Cᶜ)) ∧ TrivialDoubleCoversOn (V ∩ (range e ∩ Cᶜ)) := by
      rintro _ ⟨p, hp, rfl⟩ N' hN'
      obtain ⟨V, hV, hpV, hVN, hVc⟩ := ih _ (hk ▸ hκ p hp) (e p)
        (inter_mem hN' (he.isOpen_range.mem_nhds ⟨p, rfl⟩)) rfl
      refine ⟨V, hV, hpV, hVN.trans inter_subset_left, ?_⟩
      rwa [← inter_assoc, inter_eq_left.2 (hVN.trans inter_subset_right)]
    have hconn := isConnected_compl_submodule (F := F) (by omega)
    refine ⟨⟨?_, isPreconnected_of_extension
      (hconn.isPreconnected.image e he.continuous.continuousOn) hsub fun x hx N hN => ?_⟩, ?_⟩
    · obtain ⟨p, hp⟩ := hconn.nonempty
      obtain ⟨V, -, -, -, hV, -⟩ := hloc _ ⟨p, hp, rfl⟩ univ univ_mem
      exact hV.nonempty.mono inter_subset_right
    · obtain ⟨V, h1, h2, h3, h4, -⟩ := hloc x hx N hN
      exact ⟨V, h1, h2, h3, h4⟩
    · exact .of_extension (he.isOpen_range.inter hC.isOpen_compl) (he.isOpenMap _ hFo) hsub hloc
        ((trivialDoubleCoversOn_compl_submodule hFd).image he)
  · obtain ⟨e, F, he, h0, hr, -, -⟩ := h z (N ∩ Cᶜ) (inter_mem hN (hC.isOpen_compl.mem_nhds hz))
    refine ⟨range e, he.isOpen_range, ⟨0, h0⟩, hr.trans inter_subset_left, ?_⟩
    rw [inter_eq_left.2 (hr.trans inter_subset_right)]
    refine ⟨isConnected_range he.continuous, ?_⟩
    rw [← image_univ]
    exact (trivialDoubleCoversOn_of_starConvex isOpen_univ (mem_univ (0 : E))
      (starConvex_univ 0)).image he

/-- **Connectedness of the complement of a closed set of codimension at least two.** -/
theorem ConicalCharts.isPreconnected_diff (h : ConicalCharts E κ C 2) (hC : IsClosed C)
    {W : Set M} (hWo : IsOpen W) (hW : IsPreconnected W) : IsPreconnected (W ∩ Cᶜ) :=
  isPreconnected_of_extension hW inter_subset_left fun x hx N hN => by
    obtain ⟨V, h1, h2, h3, h4⟩ := h.exists_isConnected hC x (inter_mem hN (hWo.mem_nhds hx))
    refine ⟨V, h1, h2, h3.trans inter_subset_left, ?_⟩
    rwa [← inter_assoc, inter_eq_left.2 (h3.trans inter_subset_right)]

/-- **Double covers of the complement of a closed set of codimension at least three** are
trivial. -/
theorem ConicalCharts.trivialDoubleCoversOn_diff (h : ConicalCharts E κ C 3) (hC : IsClosed C)
    {W : Set M} (hWo : IsOpen W) (hW : TrivialDoubleCoversOn W) :
    TrivialDoubleCoversOn (W ∩ Cᶜ) :=
  .of_extension (hWo.inter hC.isOpen_compl) hWo inter_subset_left (fun x hx N hN => by
    obtain ⟨V, h1, h2, h3, h4⟩ :=
      h.exists_trivialDoubleCoversOn hC x (inter_mem hN (hWo.mem_nhds hx))
    refine ⟨V, h1, h2, h3.trans inter_subset_left, ?_⟩
    rwa [← inter_assoc, inter_eq_left.2 (h3.trans inter_subset_right)]) hW

end TopComb.Cech
