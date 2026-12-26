module

public import Mathlib.Topology.UrysohnsLemma
public import TopComb.CW.FiniteSubcomplex
public import TopComb.CW.Regular
public import PaperLib.AlgebraicTopology.SimplicialComplex.HomotopyNerve
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic
public import TauCeti.Topology.CWComplex.Classical.Normal

/-!
# CW complexes are paracompact, and the nerve theorem for open covers

* `TopComb.HomotopyLemmas.paracompactSpace_of_cwComplex`: **every CW complex is paracompact.** No
  finiteness of any kind is assumed.
* `TopComb.HomotopyLemmas.paracompactSpace_realization`: the realization of a simplicial complex,
  with the weak topology, is paracompact.
* `TopComb.HomotopyLemmas.nonempty_homotopyEquiv_nerve_of_isOpen`: the nerve theorem for open covers
  of a CW complex, and `TopComb.HomotopyLemmas.nonempty_homotopyEquiv_nerve_of_triangulable` for a
  space that is homeomorphic to the realization of a simplicial complex. The cover may be infinite,
  and it need not be locally finite.

For the first statement, let an open cover of `X` be given. By induction on the dimension, every
cell `e` gets a finite set of continuous functions `X → [0, 1]` whose cozero sets lie in members of
the cover, such that these functions vanish on every subcomplex that does not contain `e`, and such
that the cozero sets of the functions of `e` and of the cells of smaller dimension cover the closed
cell. On a compact set only finitely many of all these functions `φ a` are different from zero. So
the sums `S = ∑ φ a` and `Q = ∑ (φ a)²` are continuous and positive. The sets where `Q < 2 S φ a`
form a locally finite open cover that refines the given one.

## References

* H. Miyazaki, *The paracompactness of CW-complexes*, Tôhoku Math. J. 4 (1952), 309–313.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 4.G.
* A. Björner, *Topological methods*, Handbook of Combinatorics, Elsevier, 1995, Theorem 10.7.
-/

public section

open Set Topology Topology.RelCWComplex AbstractSimplicialComplex
open scoped ContinuousMap

universe u v

namespace TopComb.HomotopyLemmas

/-- Dependent choice along the natural numbers, where the condition on the `n`-th object involves
all earlier ones. -/
private theorem exists_forall_strongRec {D : ℕ → Type*} (P : ∀ n, (∀ m < n, D m) → D n → Prop)
    (h : ∀ n p, ∃ d, P n p d) : ∃ Φ : ∀ n, D n, ∀ n, P n (fun m _ => Φ m) (Φ n) := by
  choose g hg using h
  refine ⟨Nat.lt_wfRel.wf.fix g, fun n => ?_⟩
  rw [Nat.lt_wfRel.wf.fix_eq g n]
  exact hg n _

section CW

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]

/-- A function on a CW complex is continuous if it is continuous on every closed cell. -/
theorem continuous_of_continuousOn_closedCell {Y : Type*} [TopologicalSpace Y] {f : X → Y}
    (hf : ∀ n (i : cell (univ : Set X) n), ContinuousOn f (closedCell n i)) : Continuous f := by
  refine continuous_iff_isClosed.2 fun A hA => ?_
  refine (CWComplex.closed (univ : Set X) _ (subset_univ _)).2 fun n i => ?_
  rw [inter_comm]
  exact (hf n i).preimage_isClosed_of_isClosed isClosed_closedCell hA

/-- A compact part `T` of a closed cell `e` that contains no point of the frontier is covered by the
cozero sets of finitely many functions that lie in members of a given open cover and that vanish on
all subcomplexes without the cell `e`. -/
private theorem exists_finset_functions {κ : Type*} {U : κ → Set X} (hU : ∀ k, IsOpen (U k))
    (hcover : ⋃ k, U k = univ) (n : ℕ) (i : cell (univ : Set X) n) (W : Set X) (hW : IsOpen W) :
    ∃ F : Finset C(X, ℝ), (∀ f ∈ F, (∀ x, 0 ≤ f x) ∧ (∃ k, ∀ x, f x ≠ 0 → x ∈ U k) ∧
        ∀ E : Subcomplex (univ : Set X), i ∉ E.I n → ∀ x ∈ E, f x = 0) ∧
      (cellFrontier n i ⊆ W → ∀ x ∈ closedCell n i, x ∈ W ∨ ∃ f ∈ F, f x ≠ 0) := by
  classical
  by_cases hfr : cellFrontier n i ⊆ W
  swap
  · exact ⟨∅, by simp, fun h => absurd h hfr⟩
  let Z : Subcomplex (univ : Set X) := unionSubcomplex {E | i ∉ E.I n}
  have hiZ : i ∉ Z.I n := fun h => by
    obtain ⟨E, hE, hiE⟩ := (mem_unionSubcomplex_I _).1 h
    exact hE hiE
  have hZ : ∀ x ∈ openCell n i, x ∉ Z := fun x hx hxZ =>
    hiZ ((Z.mem_I_iff_of_mem_openCell hx).2 hxZ)
  have hT : IsCompact (closedCell n i \ W) := isCompact_closedCell.diff hW
  have hTo : closedCell n i \ W ⊆ openCell n i := fun x hx => by
    have := hx.1
    rw [← cellFrontier_union_openCell_eq_closedCell] at this
    exact this.resolve_left fun h => hx.2 (hfr h)
  have key : ∀ x ∈ closedCell n i \ W, ∃ f : C(X, ℝ), ((∀ x, 0 ≤ f x) ∧
      (∃ k, ∀ x, f x ≠ 0 → x ∈ U k) ∧ ∀ y ∈ Z, f y = 0) ∧ f x ≠ 0 := fun x hx => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hcover.ge (mem_univ x))
    obtain ⟨f, hf₀, hf₁, hf⟩ := exists_continuous_zero_one_of_isClosed
      (s := (U k)ᶜ ∪ Z) (t := {x}) ((hU k).isClosed_compl.union Z.closed) isClosed_singleton
      (disjoint_singleton_right.2 fun h => h.elim (fun h => h hk) (hZ x (hTo hx)))
    refine ⟨f, ⟨fun y => (hf y).1, ⟨k, fun y hy => ?_⟩, fun y hy => hf₀ (Or.inr hy)⟩, ?_⟩
    · by_contra hyk
      exact hy (hf₀ (Or.inl hyk))
    · rw [hf₁ rfl]
      exact one_ne_zero
  choose! f hf hfx using key
  obtain ⟨t, ht⟩ := hT.elim_nhds_subcover' (fun x _ => {y | f x y ≠ 0}) fun x hx =>
    ((f x).continuous.isOpen_preimage _ isOpen_ne).mem_nhds (hfx x hx)
  refine ⟨t.image fun x => f x.1, fun g hg => ?_, fun _ x hx => ?_⟩
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨h₁, h₂, h₃⟩ := hf x x.2
    exact ⟨h₁, h₂, fun E hE y hy => h₃ y (le_unionSubcomplex (S := {E | i ∉ E.I n}) hE hy)⟩
  · by_cases hxW : x ∈ W
    · exact Or.inl hxW
    · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht ⟨hx, hxW⟩)
      exact Or.inr ⟨f y, Finset.mem_image_of_mem _ hy, hxy⟩

/-- For every open cover of a CW complex there is a family of continuous functions with nonnegative
values whose cozero sets cover the space and are contained in members of the cover, such that only
finitely many functions of the family do not vanish on a given closed cell. -/
private theorem exists_family_functions {κ : Type*} {U : κ → Set X} (hU : ∀ k, IsOpen (U k))
    (hcover : ⋃ k, U k = univ) :
    ∃ (A : Type u) (φ : A → C(X, ℝ)), (∀ a x, 0 ≤ φ a x) ∧
      (∀ a, ∃ k, ∀ x, φ a x ≠ 0 → x ∈ U k) ∧ (∀ x, ∃ a, φ a x ≠ 0) ∧
      ∀ K : Set X, IsCompact K → ∃ F : Finset A, ∀ a ∉ F, ∀ x ∈ K, φ a x = 0 := by
  classical
  obtain ⟨Φ, hΦ⟩ := exists_forall_strongRec
    (D := fun n => cell (univ : Set X) n → Finset C(X, ℝ))
    (fun n p d => ∀ i, (∀ f ∈ d i, (∀ x, 0 ≤ f x) ∧ (∃ k, ∀ x, f x ≠ 0 → x ∈ U k) ∧
        ∀ E : Subcomplex (univ : Set X), i ∉ E.I n → ∀ x ∈ E, f x = 0) ∧
      (cellFrontier n i ⊆ {x | ∃ m, ∃ hm : m < n, ∃ j, ∃ f ∈ p m hm j, f x ≠ 0} →
        ∀ x ∈ closedCell n i, (∃ m, ∃ hm : m < n, ∃ j, ∃ f ∈ p m hm j, f x ≠ 0) ∨
          ∃ f ∈ d i, f x ≠ 0)) fun n p => by
      have hW : IsOpen {x | ∃ m, ∃ hm : m < n, ∃ j, ∃ f ∈ p m hm j, f x ≠ 0} := by
        simp only [ofPred_exists, ofPred_and]
        refine isOpen_iUnion fun m => isOpen_iUnion fun hm => isOpen_iUnion fun j =>
          isOpen_iUnion fun f => ?_
        exact isOpen_const.inter (isOpen_ne.preimage f.continuous)
      choose d hd using fun i => exists_finset_functions hU hcover n i _ hW
      exact ⟨d, hd⟩
  have hclosed : ∀ n (i : cell (univ : Set X) n), ∀ x ∈ closedCell n i,
      ∃ m ≤ n, ∃ j, ∃ f ∈ Φ m j, f x ≠ 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i x hx
      have hfr : cellFrontier n i ⊆
          {x | ∃ m, ∃ _ : m < n, ∃ j, ∃ f ∈ Φ m j, f x ≠ 0} := fun y hy => by
        obtain ⟨I, hI⟩ := CWComplex.cellFrontier_subset_finite_closedCell n i
        obtain ⟨m, hm, j, -, hyj⟩ : ∃ m < n, ∃ j ∈ I m, y ∈ closedCell m j := by
          simpa only [mem_iUnion, exists_prop] using hI hy
        obtain ⟨m', hm', j', f, hf, hfy⟩ := ih m hm j y hyj
        exact ⟨m', hm'.trans_lt hm, j', f, hf, hfy⟩
      rcases (hΦ n i).2 hfr x hx with ⟨m, hm, j, f, hf, hfx⟩ | ⟨f, hf, hfx⟩
      · exact ⟨m, hm.le, j, f, hf, hfx⟩
      · exact ⟨n, le_rfl, i, f, hf, hfx⟩
  refine ⟨Σ p : Σ n, cell (univ : Set X) n, {f // f ∈ Φ p.1 p.2}, fun a => a.2.1,
    fun a => ((hΦ a.1.1 a.1.2).1 _ a.2.2).1, fun a => ((hΦ a.1.1 a.1.2).1 _ a.2.2).2.1,
    fun x => ?_, fun K hK => ?_⟩
  · obtain ⟨p, hp⟩ := CW.exists_cell_mem_openCell (mem_univ x)
    obtain ⟨m, -, j, f, hf, hfx⟩ := hclosed p.1 p.2 x (openCell_subset_closedCell _ _ hp)
    exact ⟨⟨⟨m, j⟩, f, hf⟩, hfx⟩
  · obtain ⟨E, hE, hKE⟩ := exists_finite_subcomplex_of_isCompact hK (subset_univ _)
    have hfin := (finite_subcomplexCells_iff E).2 hE
    refine ⟨hfin.toFinset.sigma fun p => (Φ p.1 p.2).attach, fun a ha x hx => ?_⟩
    refine ((hΦ a.1.1 a.1.2).1 _ a.2.2).2.2 E (fun h => ha ?_) x (hKE hx)
    exact Finset.mem_sigma.2 ⟨hfin.mem_toFinset.2 h, Finset.mem_attach _ _⟩

variable (X) in
/-- **CW complexes are paracompact** (H. Miyazaki, *The paracompactness of CW-complexes*, Tôhoku
Math. J. 4 (1952)). The complex may have infinitely many cells and need not be locally finite. -/
theorem paracompactSpace_of_cwComplex : ParacompactSpace X := by
  classical
  refine ⟨fun κ U hU hcover => ?_⟩
  obtain ⟨A, φ, h0, hφU, hpos, hfin⟩ := exists_family_functions hU hcover
  -- sums over the family are continuous
  have hcont : ∀ ψ : A → X → ℝ, (∀ a, Continuous (ψ a)) → (∀ a x, φ a x = 0 → ψ a x = 0) →
      Continuous fun x => ∑ᶠ a, ψ a x := fun ψ hψ hψ0 => by
    refine continuous_of_continuousOn_closedCell fun n i => ?_
    obtain ⟨F, hF⟩ := hfin _ (isCompact_closedCell (n := n) (i := i))
    refine (continuous_finsetSum F fun a _ => hψ a).continuousOn.congr fun x hx => ?_
    refine finsum_eq_sum_of_support_subset _ fun a ha => ?_
    by_contra haF
    exact ha (hψ0 a x (hF a haF x hx))
  let S : X → ℝ := fun x => ∑ᶠ a, φ a x
  let Q : X → ℝ := fun x => ∑ᶠ a, φ a x ^ 2
  have hS : Continuous S := hcont _ (fun a => (φ a).continuous) fun a x h => h
  have hQ : Continuous Q := hcont _ (fun a => (φ a).continuous.pow 2) fun a x h => by simp [h]
  have hsum : ∀ x, ∃ F : Finset A, (∀ a ∉ F, φ a x = 0) ∧ S x = ∑ a ∈ F, φ a x ∧
      Q x = ∑ a ∈ F, φ a x ^ 2 := fun x => by
    obtain ⟨F, hF⟩ := hfin {x} isCompact_singleton
    refine ⟨F, fun a ha => hF a ha x rfl, finsum_eq_sum_of_support_subset _ fun a ha => ?_,
      finsum_eq_sum_of_support_subset _ fun a ha => ?_⟩ <;> by_contra haF
    · exact ha (hF a haF x rfl)
    · exact ha (by simp [hF a haF x rfl])
  have hQpos : ∀ x, 0 < Q x := fun x => by
    obtain ⟨F, hF, -, hQF⟩ := hsum x
    obtain ⟨a, ha⟩ := hpos x
    rw [hQF]
    exact Finset.sum_pos' (fun a _ => sq_nonneg _)
      ⟨a, by_contra fun h => ha (hF a h), by positivity⟩
  have hSpos : ∀ x, 0 < S x := fun x => by
    obtain ⟨F, hF, hSF, -⟩ := hsum x
    obtain ⟨a, ha⟩ := hpos x
    rw [hSF]
    exact Finset.sum_pos' (fun a _ => h0 a x)
      ⟨a, by_contra fun h => ha (hF a h), (h0 a x).lt_of_ne' ha⟩
  refine ⟨A, fun a => {x | Q x < 2 * S x * φ a x}, fun a => ?_, ?_, fun x => ?_, fun a => ?_⟩
  · exact isOpen_lt hQ ((hS.const_mul 2).mul (φ a).continuous)
  · refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    by_contra! h
    obtain ⟨F, hF, hSF, hQF⟩ := hsum x
    have h1 : 2 * S x * ∑ a ∈ F, φ a x ^ 2 ≤ Q x * ∑ a ∈ F, φ a x := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      have h2 := mul_le_mul_of_nonneg_right (not_lt.1 (h a)) (h0 a x)
      rwa [mul_assoc, ← sq] at h2
    rw [← hSF, ← hQF] at h1
    nlinarith [mul_pos (hSpos x) (hQpos x)]
  · obtain ⟨F, hF, hSF, hQF⟩ := hsum x
    have hc : Continuous fun y => 2 * S y * (S y - ∑ a ∈ F, φ a y) :=
      (hS.const_mul 2).mul (hS.sub (continuous_finsetSum F fun a _ => (φ a).continuous))
    refine ⟨{y | 2 * S y * (S y - ∑ a ∈ F, φ a y) < Q y}, (isOpen_lt hc hQ).mem_nhds ?_,
      F.finite_toSet.subset ?_⟩
    · change 2 * S x * (S x - ∑ a ∈ F, φ a x) < Q x
      rw [← hSF, sub_self, mul_zero]
      exact hQpos x
    · rintro a ⟨y, hya, hy⟩
      by_contra haF
      obtain ⟨F', hF', hSF', -⟩ := hsum y
      have h2 : φ a y ≤ S y - ∑ a ∈ F, φ a y := by
        rw [le_sub_iff_add_le, ← Finset.sum_insert (f := fun a => φ a y) haF]
        have h3 : S y = ∑ b ∈ F' ∪ insert a F, φ b y := by
          rw [hSF']
          exact Finset.sum_subset Finset.subset_union_left fun b _ hb => hF' b hb
        rw [h3]
        exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
          fun b _ _ => h0 b y
      have h4 := mul_le_mul_of_nonneg_left h2 (mul_pos two_pos (hSpos y)).le
      exact lt_irrefl _ ((hya.trans_le h4).trans hy)
  · obtain ⟨k, hk⟩ := hφU a
    refine ⟨k, fun x hx => hk x fun h => ?_⟩
    have : Q x < 2 * S x * φ a x := hx
    rw [h, mul_zero] at this
    exact lt_irrefl _ (this.trans (hQpos x))

/-- **The nerve theorem for open covers of CW complexes.** Let `U` be an open cover of a CW complex
such that every nonempty intersection of finitely many of the sets `U i` is contractible. Then the
CW complex is homotopy equivalent to the nerve of the cover. The complex and the cover may be
infinite, and the cover need not be locally finite. -/
theorem nonempty_homotopyEquiv_nerve_of_isOpen {ι : Type v} (U : ι → Set X)
    (hU : ∀ i, (U i).Nonempty) (hopen : ∀ i, IsOpen (U i)) (hcover : ⋃ i, U i = univ)
    (hcontr : ∀ J : Finset ι, J.Nonempty → (⋂ i ∈ J, U i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ J, U i)) :
    Nonempty (X ≃ₕ (nerve U hU).Realization) :=
  have := paracompactSpace_of_cwComplex X
  nerveHomotopyEquiv_of_t2 U hopen hU hcover hcontr

end CW

/-- **The realization of a simplicial complex is paracompact.** The realization has the weak
topology; the complex may be infinite and need not be locally finite. -/
theorem paracompactSpace_realization {V : Type*} (K : AbstractSimplicialComplex V) :
    ParacompactSpace K.Realization := by
  classical
  let := linearOrderOfSTO (WellOrderingRel (α := V))
  let := realizationCWComplex K
  exact paracompactSpace_of_cwComplex _

/-- **The nerve theorem for open covers of triangulable spaces** (A. Weil, *Sur les théorèmes de de
Rham*, Comment. Math. Helv. 26 (1952); W.-T. Wu, *On a theorem of Leray*, 1962; M. C. McCord,
*Homotopy type comparison of a space with complexes associated with its open covers*, Proc. Amer.
Math. Soc. 18 (1967); A. Björner, *Topological methods*, Handbook of Combinatorics, 1995, Theorem
10.7, for locally finite covers). Let `X` be homeomorphic to the realization of a simplicial
complex, and let `U` be an open cover of `X` such that every nonempty intersection of finitely many
of the sets `U i` is contractible. Then `X` is homotopy equivalent to the nerve of the cover. The
complex and the cover may be infinite. -/
theorem nonempty_homotopyEquiv_nerve_of_triangulable {X : Type u} [TopologicalSpace X] {V : Type*}
    (K : AbstractSimplicialComplex V) (e : X ≃ₜ K.Realization) {ι : Type v} (U : ι → Set X)
    (hU : ∀ i, (U i).Nonempty) (hopen : ∀ i, IsOpen (U i)) (hcover : ⋃ i, U i = univ)
    (hcontr : ∀ J : Finset ι, J.Nonempty → (⋂ i ∈ J, U i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ J, U i)) :
    Nonempty (X ≃ₕ (nerve U hU).Realization) :=
  have := paracompactSpace_realization K
  have : ParacompactSpace X := e.isClosedEmbedding.paracompactSpace
  have : T2Space X := e.isEmbedding.t2Space
  nerveHomotopyEquiv_of_t2 U hopen hU hcover hcontr

end TopComb.HomotopyLemmas
