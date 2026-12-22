module

public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Algebra.Group.Pointwise
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.Algebra.DirectSum.Module

/-!
# The kernel of a covering homomorphism onto a compact group

Let `p : E → G` be a homomorphism of topological groups that is a covering map, with `E`
connected and `G` compact and connected. This file proves the topological facts about the kernel
`D = ker p` used in the proof of Weyl's theorem (Bredon, *Introduction to Compact Transformation
Groups*, Theorem 0.6.10, p. 30) by averaging:

* `TopComb.SemisimpleCover.ker_le_center`: `D` is central;
* `TopComb.SemisimpleCover.locallyCompactSpace`, `firstCountableTopology`: `E` is locally
  compact (and first countable) when `G` is;
* `TopComb.SemisimpleCover.exists_isCompact_mul_ker`: a compact symmetric neighbourhood `L` of
  `1` in `E` with `E = L D`;
* `TopComb.SemisimpleCover.fg_ker`: `D` is finitely generated, by the finite set `D ∩ L⁻¹ L L`;
* `TopComb.SemisimpleCover.exists_pi_int`: there is an additive map `ψ : D → ℤⁿ` with finite
  kernel (the structure theorem of finitely generated abelian groups).
-/

@[expose] public section

open Set Topology Function Filter
open scoped Pointwise

namespace TopComb.SemisimpleCover

variable {E G : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {p : E →* G}

omit [IsTopologicalGroup G] in
/-- **The kernel of a covering homomorphism is central.** For a homomorphism `p` of topological
groups that is a covering map, with `E` connected, `x ↦ x d x⁻¹` is a continuous map from `E`
into the discrete fibre over `1`, hence constant. -/
theorem ker_le_center (hp : IsCoveringMap p) [PreconnectedSpace E] :
    p.ker ≤ Subgroup.center E := by
  intro d hd
  have hdisc := (hp 1).discreteTopology_fiber
  let c : E → p ⁻¹' {1} := fun x ↦ ⟨x * d * x⁻¹, by
    simp [MonoidHom.mem_ker.mp hd]⟩
  have hc : Continuous c := by fun_prop
  refine Subgroup.mem_center_iff.mpr fun g ↦ ?_
  have := congrArg Subtype.val (hc.isConst_of_preconnectedSpace g 1)
  simp only [c, one_mul, inv_one, mul_one] at this
  calc g * d = g * d * g⁻¹ * g := by rw [inv_mul_cancel_right]
    _ = d * g := by rw [this]

omit [IsTopologicalGroup E] [IsTopologicalGroup G] in
/-- **Kernels are closed**: the kernel of a continuous homomorphism to a `T₁` group is closed. -/
theorem isClosed_ker [T1Space G] (hp : Continuous p) : IsClosed (p.ker : Set E) := by
  rw [show (p.ker : Set E) = p ⁻¹' {1} from rfl]
  exact isClosed_singleton.preimage hp

omit [IsTopologicalGroup E] in
/-- **Covering homomorphisms are surjective**: a covering homomorphism onto a connected group is
surjective, since its range is an open subgroup. -/
theorem surjective (hp : IsCoveringMap p) [ConnectedSpace G] : Surjective p := by
  have ho : IsOpen (p.range : Set G) := by
    rw [MonoidHom.coe_range]; exact hp.isOpenMap.isOpen_range
  have hc := Subgroup.isClosed_of_isOpen _ ho
  have := (IsClopen.eq_univ ⟨hc, ho⟩ ⟨1, p.range.one_mem⟩)
  intro g
  have hg : g ∈ (p.range : Set G) := this ▸ mem_univ g
  exact hg

omit [IsTopologicalGroup G] in
/-- **The total space is locally compact.** A covering homomorphism onto a locally compact group
has a locally compact total space: a compact neighbourhood of `p 1` inside the target of a local
inverse gives a compact neighbourhood of `1`. -/
theorem locallyCompactSpace (hp : IsCoveringMap p) [LocallyCompactSpace G] :
    LocallyCompactSpace E := by
  obtain ⟨e, he1, hep⟩ := hp.isLocalHomeomorph 1
  have hpe : e 1 ∈ e.target := e.map_source he1
  obtain ⟨K, hKn, hKt, hKc⟩ := local_compact_nhds (e.open_target.mem_nhds hpe)
  refine IsCompact.locallyCompactSpace_of_mem_nhds_of_group
    (hKc.image_of_continuousOn (e.continuousOn_symm.mono hKt)) (x := 1) ?_
  have h := e.symm.image_mem_nhds (x := e 1) hpe hKn
  rwa [e.left_inv he1] at h

omit [IsTopologicalGroup E] [IsTopologicalGroup G] in
/-- **The total space is first countable** when the base is: near each point a covering map is
an open embedding. -/
theorem firstCountableTopology (hp : IsCoveringMap p) [FirstCountableTopology G] :
    FirstCountableTopology E := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨e, hxe, -⟩ := hp.isLocalHomeomorph x
  have : FirstCountableTopology e.source :=
    (e.isOpenEmbedding_restrict.isEmbedding).firstCountableTopology
  have h := (e.open_source.isOpenEmbedding_subtypeVal).map_nhds_eq ⟨x, hxe⟩
  rw [← h]
  infer_instance

/-- **A compact fundamental set.** For a covering homomorphism `p` onto a compact connected group,
with `E` locally compact, there is a compact symmetric neighbourhood `L` of `1` in `E` such that
every `x ∈ E` is `l d` with `l ∈ L` and `p d = 1`. -/
theorem exists_isCompact_mul_ker (hp : IsCoveringMap p) [CompactSpace G] [ConnectedSpace G]
    [LocallyCompactSpace E] :
    ∃ L : Set E, IsCompact L ∧ L ∈ 𝓝 1 ∧ L⁻¹ = L ∧ ∀ x : E, ∃ l ∈ L, l⁻¹ * x ∈ p.ker := by
  choose N hNc hNn using fun x : E ↦ exists_compact_mem_nhds x
  have hcov : (univ : Set G) ⊆ ⋃ x : E, p '' interior (N x) := fun g _ ↦ by
    obtain ⟨x, rfl⟩ := surjective hp g
    exact mem_iUnion.2 ⟨x, x, mem_interior_iff_mem_nhds.2 (hNn x), rfl⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _
    (fun x ↦ hp.isOpenMap _ isOpen_interior) hcov
  let L₀ : Set E := N 1 ∪ ⋃ x ∈ t, N x
  have hL₀ : IsCompact L₀ := (hNc 1).union (t.isCompact_biUnion fun x _ ↦ hNc x)
  refine ⟨L₀ ∪ L₀⁻¹, hL₀.union hL₀.inv, mem_of_superset (hNn 1) fun y hy ↦ .inl (.inl hy),
    by rw [union_inv, inv_inv, union_comm], fun x ↦ ?_⟩
  obtain ⟨y, hyt, hy⟩ := mem_iUnion₂.1 (ht (mem_univ (p x)))
  obtain ⟨l, hl, hlx⟩ := hy
  refine ⟨l, .inl (.inr (mem_biUnion hyt (interior_subset hl))), ?_⟩
  rw [MonoidHom.mem_ker, map_mul, map_inv, hlx, inv_mul_cancel]

omit [IsTopologicalGroup E] [IsTopologicalGroup G] in
/-- **The kernel is discrete**: a compact set meets the kernel of a covering homomorphism to a
`T₁` group in a finite set. -/
theorem finite_ker_inter [T1Space G] (hp : IsCoveringMap p) {K : Set E} (hK : IsCompact K) :
    ((p.ker : Set E) ∩ K).Finite := by
  have hdisc : DiscreteTopology p.ker := (hp 1).discreteTopology_fiber
  have hce : IsClosedEmbedding ((↑) : p.ker → E) :=
    (isClosed_ker hp.continuous).isClosedEmbedding_subtypeVal
  have hfin := (hce.isCompact_preimage hK).finite_of_discrete
  refine (hfin.image ((↑) : p.ker → E)).subset fun x hx ↦ ?_
  exact ⟨⟨x, hx.1⟩, hx.2, rfl⟩

/-- **The kernel is finitely generated.** For a covering homomorphism `p` from a connected group
onto a compact connected `T₁` group, with `E` locally compact, `ker p` is generated by the finite
set `ker p ∩ L⁻¹ L L`, for `L` as in `exists_isCompact_mul_ker`: the elements `l d`, with `l ∈ L`
and `d` in the subgroup so generated, form a set stable under right multiplication by `L`, which
contains the open, hence full, subgroup generated by `L`. -/
theorem fg_ker [T1Space G] (hp : IsCoveringMap p) [CompactSpace G] [ConnectedSpace G]
    [ConnectedSpace E] [LocallyCompactSpace E] : p.ker.FG := by
  obtain ⟨L, hLc, hLn, hLi, hL⟩ := exists_isCompact_mul_ker hp
  have hcen := ker_le_center hp
  set S : Set E := (p.ker : Set E) ∩ (L⁻¹ * L * L)
  have hS : S.Finite := finite_ker_inter hp ((hLc.inv.mul hLc).mul hLc)
  set D' := Subgroup.closure S
  have hD' : D' ≤ p.ker := (Subgroup.closure_le _).2 inter_subset_left
  have h1L : (1 : E) ∈ L := mem_of_mem_nhds hLn
  -- the set `L D'` is stable under right multiplication by `L`
  have hstep : ∀ x : E, (∃ l ∈ L, l⁻¹ * x ∈ D') → ∀ m ∈ L, ∃ l ∈ L, l⁻¹ * (x * m) ∈ D' := by
    rintro x ⟨l, hl, hd⟩ m hm
    obtain ⟨l', hl', hk⟩ := hL (l * m)
    refine ⟨l', hl', ?_⟩
    have hs : l'⁻¹ * (l * m) ∈ S := ⟨hk, by
      rw [← mul_assoc]; exact Set.mul_mem_mul (Set.mul_mem_mul (Set.inv_mem_inv.2 hl') hl) hm⟩
    have hc : l⁻¹ * x * m = m * (l⁻¹ * x) :=
      (Subgroup.mem_center_iff.1 (hcen (hD' hd)) m).symm
    have : l'⁻¹ * (x * m) = l'⁻¹ * (l * m) * (l⁻¹ * x) := by
      calc l'⁻¹ * (x * m) = l'⁻¹ * l * (l⁻¹ * x * m) := by group
        _ = l'⁻¹ * l * (m * (l⁻¹ * x)) := by rw [hc]
        _ = _ := by group
    rw [this]
    exact D'.mul_mem (Subgroup.subset_closure hs) hd
  have hall : ∀ x ∈ Subgroup.closure L, ∃ l ∈ L, l⁻¹ * x ∈ D' := by
    intro x hx
    refine Subgroup.closure_induction_right ?_ (fun x _ y hy ih ↦ hstep x ih y hy)
      (fun x _ y hy ih ↦ hstep x ih y⁻¹ (by rw [← hLi]; exact Set.inv_mem_inv.2 hy)) hx
    exact ⟨1, h1L, by simp [D'.one_mem]⟩
  have htop : Subgroup.closure L = ⊤ := by
    have ho : IsOpen (Subgroup.closure L : Set E) :=
      Subgroup.isOpen_of_mem_nhds _ (g := 1) (mem_of_superset hLn Subgroup.subset_closure)
    have := IsClopen.eq_univ ⟨Subgroup.isClosed_of_isOpen _ ho, ho⟩ ⟨1, Subgroup.one_mem _⟩
    exact SetLike.coe_injective (this.trans Subgroup.coe_top.symm)
  refine (Subgroup.fg_iff _).2 ⟨S, le_antisymm (by rw [Subgroup.closure_le]; exact
    inter_subset_left) fun d hd ↦ ?_, hS⟩
  obtain ⟨l, hl, hld⟩ := hall d (htop ▸ Subgroup.mem_top d)
  have hlk : l ∈ p.ker := by
    have := hD' hld
    rw [MonoidHom.mem_ker, map_mul, map_inv, MonoidHom.mem_ker.1 hd, mul_one, inv_eq_one] at this
    exact this
  have hlS : l ∈ S := ⟨hlk, by
    rw [show l = 1⁻¹ * 1 * l by group]
    exact Set.mul_mem_mul (Set.mul_mem_mul (Set.inv_mem_inv.2 h1L) h1L) hl⟩
  rw [show d = l * (l⁻¹ * d) by group]
  exact D'.mul_mem (Subgroup.subset_closure hlS) hld

/-- **Finitely generated commutative groups map to `ℤⁿ` with finite kernel.** A finitely
generated group `D` whose elements commute has an additive map `ψ : D → ℤⁿ` whose zero set is
finite: the projection to the free part in the structure theorem
`D ≅ ℤⁿ × ⨁ᵢ ℤ/qᵢ^{eᵢ}`. -/
theorem exists_pi_int {D : Type*} [Group D] [Group.FG D] (hcomm : ∀ a b : D, a * b = b * a) :
    ∃ (n : ℕ) (ψ : D → Fin n → ℤ), (∀ a b, ψ (a * b) = ψ a + ψ b) ∧ {d | ψ d = 0}.Finite := by
  let _ : CommGroup D := { ‹Group D› with mul_comm := hcomm }
  obtain ⟨n, ι, _, q, hq, e, ⟨φ⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod (Additive D)
  have : ∀ i, NeZero (q i ^ e i) := fun i ↦ ⟨pow_ne_zero _ (hq i).ne_zero⟩
  have : Finite (DirectSum ι fun i ↦ ZMod (q i ^ e i)) :=
    Finite.of_equiv _ (DirectSum.linearEquivFunOnFintype ℤ ι _).symm.toEquiv
  refine ⟨n, fun d ↦ ⇑(φ (Additive.ofMul d)).1, fun a b ↦ ?_, ?_⟩
  · dsimp only
    rw [ofMul_mul, map_add, Prod.fst_add, Finsupp.coe_add]
  · refine (Set.finite_range fun t : DirectSum ι (fun i ↦ ZMod (q i ^ e i)) ↦
      (φ.symm (0, t)).toMul).subset fun d hd ↦ ⟨(φ (Additive.ofMul d)).2, ?_⟩
    have h0 : (φ (Additive.ofMul d)).1 = 0 := DFunLike.coe_injective hd
    dsimp only
    rw [← h0, Prod.mk.eta, AddEquiv.symm_apply_apply, toMul_ofMul]

end TopComb.SemisimpleCover
