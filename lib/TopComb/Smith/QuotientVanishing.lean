module

public import TopComb.Smith.Acyclic
public import TopComb.Smith.PairSequence

@[expose] public section

/-!
# Vanishing homology of orbit spaces (Theorem III.5.5)

Bredon, *Introduction to Compact Transformation Groups*, Theorem III.5.5 (p. 132): let `K` be a
regular `G`-complex, `G` finite, `L` an invariant subcomplex, and assume that for a prime `p`,
`H_i(K^P, L^P; 𝔽_p) = 0` for `i ≤ n` and all `p`-subgroups `P` of `G`. Then
`H_i(K/G, L/G; 𝔽_p) = 0` for `i ≤ n`; if this holds for all primes and `H_i(K, L; ℤ) = 0` for
`i ≤ n`, then `H_i(K/G, L/G; ℤ) = 0` for `i ≤ n`.

The book's inductive step for `p`-groups ("the usual inductive argument") is carried out
as follows: for `Z ⊴ P` of order `p` and `Z ≤ Q ≤ P`, the fixed subcomplex `(K/Z)^{Q/Z}` is
`X/Z`, where `X` is the full subcomplex of `K` on the vertices `v` with `Q v = Z v`
(`Smith.qzVertices`). Every face of `X` lies in `K^Q` or in `K^H` for a single
isotropy group `H = Q_v` (`Smith.isoGroup_le_of_mem_face`, from condition (B) for `Z`), which
gives `H_i(X, X ∩ L) = 0` for `i ≤ n` from the hypotheses on `K^Q` and the `K^H`
(`Smith.chainVanishing_qzVertices`), and `X^Z = K^Q`.

* `Smith.SuppIn`, `Smith.ChainVanishing`: chains of `(K, L)` supported on the faces in a set of
  vertices, and the vanishing of the homology of the full subcomplex on that set, in terms of
  these chains (`Smith.subsingleton_homology_restrict_iff`).
* `X` as a regular `Z`-complex (`Smith.isRegularAction_restrict`, `Smith.qzMulAction`),
  `X^Z = K^Q` (`Smith.qzFixedEquiv`) and `X/Z ≅ (K/Z)^{Q/Z}` (`Smith.qzQuotientEquiv`,
  `Smith.mem_preQuotient_restrict_iff`); `(K/Z)/(P/Z) ≅ K/P` for pairs
  (`Smith.relChainComplexQuotientQuotientIsoRel`).
* **Theorem III.5.5**: for `p`-groups (`Smith.quotient_subsingleton_homology_of_isPGroup`), for
  finite groups (`Smith.quotient_subsingleton_homology_of_pSubgroups`) and the integral clause
  (`Smith.quotient_subsingleton_homology_int_of_pSubgroups`).
-/

noncomputable section

open Finset Finsupp CategoryTheory CategoryTheory.Limits TauCeti AbstractSimplicialComplex

namespace TopComb.Smith

universe u v

section Exactness

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} (R : Type v) [Ring R]

/-- `H_0(K, L) = 0` iff every `0`-chain is a boundary. -/
theorem subsingleton_homology_zero_iff :
    Subsingleton ((relChainComplex K L R).homology 0) ↔
      ∀ x : RelChain K L R 0, ∃ y : RelChain K L R 1, RelChain.boundary R 0 y = x := by
  rw [← ModuleCat.isZero_iff_subsingleton, ← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ 1 0 0 (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  constructor
  · intro h x
    obtain ⟨y, hy⟩ := h x (by
      change ((relChainComplex K L R).d 0 0).hom x = 0
      rw [(relChainComplex K L R).shape 0 0 (by simp)]
      rfl)
    exact ⟨y, hy⟩
  · intro h x _
    obtain ⟨y, hy⟩ := h x
    exact ⟨y, hy⟩

/-- `H_{k+1}(K, L) = 0` iff every relative `(k+1)`-cycle is a boundary. -/
theorem subsingleton_homology_succ_iff (k : ℕ) :
    Subsingleton ((relChainComplex K L R).homology (k + 1)) ↔
      ∀ x : RelChain K L R (k + 1), RelChain.boundary R k x = 0 →
        ∃ y : RelChain K L R (k + 2), RelChain.boundary R (k + 1) y = x := by
  rw [← ModuleCat.isZero_iff_subsingleton, ← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ (k + 2) (k + 1) k (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  have hg : ∀ x : RelChain K L R (k + 1),
      ((relChainComplex K L R).sc' (k + 2) (k + 1) k).g.hom x = RelChain.boundary R k x :=
    fun x => by
      change ((relChainComplex K L R).d (k + 1) k).hom x = _
      rw [relChainComplex_d]
      rfl
  have hf : ∀ y : RelChain K L R (k + 2),
      ((relChainComplex K L R).sc' (k + 2) (k + 1) k).f.hom y = RelChain.boundary R (k + 1) y :=
    fun y => by
      change ((relChainComplex K L R).d (k + 1 + 1) (k + 1)).hom y = _
      rw [relChainComplex_d]
      rfl
  constructor
  · intro h x hx
    obtain ⟨y, hy⟩ := h x ((hg x).trans hx)
    exact ⟨y, (hf y).symm.trans hy⟩
  · intro h x hx
    obtain ⟨y, hy⟩ := h x ((hg x).symm.trans hx)
    exact ⟨y, (hf y).trans hy⟩

end Exactness

section Support

variable {ι : Type u} {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {R : Type v} [Ring R] {n : ℕ}

/-- A chain of `(K, L)` is supported in `S` if its cells have their vertices in `S`. -/
def SuppIn (S : Set ι) (x : RelChain K L R n) : Prop :=
  ∀ c ∈ x.support, (↑c.cell.1.1 : Set ι) ⊆ S

theorem SuppIn.zero (S : Set ι) : SuppIn S (0 : RelChain K L R n) := by
  simp [SuppIn]

theorem SuppIn.add {S : Set ι} {x y : RelChain K L R n} (hx : SuppIn S x) (hy : SuppIn S y) :
    SuppIn S (x + y) := fun c hc => by
  classical
  rcases Finset.mem_union.mp (Finsupp.support_add hc) with h | h
  exacts [hx c h, hy c h]

theorem SuppIn.neg {S : Set ι} {x : RelChain K L R n} (hx : SuppIn S x) : SuppIn S (-x) :=
  fun c hc => hx c (by simpa using hc)

theorem SuppIn.sub {S : Set ι} {x y : RelChain K L R n} (hx : SuppIn S x) (hy : SuppIn S y) :
    SuppIn S (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem SuppIn.sum {S : Set ι} {α : Type*} (s : Finset α) {x : α → RelChain K L R n}
    (hx : ∀ a ∈ s, SuppIn S (x a)) : SuppIn S (∑ a ∈ s, x a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using SuppIn.zero S
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    exact (hx a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hx b (Finset.mem_insert_of_mem hb))

theorem SuppIn.mono {S T : Set ι} {x : RelChain K L R n} (hx : SuppIn S x) (hST : S ⊆ T) :
    SuppIn T x :=
  fun c hc => (hx c hc).trans hST

theorem SuppIn.filter {S : Set ι} (p : RelCell K L n → Prop) [DecidablePred p]
    {x : RelChain K L R n} (hx : SuppIn S x) : SuppIn S (x.filter p) :=
  fun c hc => by
    rw [Finsupp.support_filter] at hc
    exact hx c (Finset.mem_filter.mp hc).1

theorem suppIn_filter (S : Set ι) [DecidablePred fun c : RelCell K L n => (↑c.cell.1.1 : Set ι) ⊆ S]
    (x : RelChain K L R n) :
    SuppIn S (x.filter fun c => (↑c.cell.1.1 : Set ι) ⊆ S) := fun c hc => by
  rw [Finsupp.support_filter] at hc
  exact (Finset.mem_filter.mp hc).2

variable [LinearOrder ι]

/-- The boundary of a chain supported in `S` is supported in `S`. -/
theorem SuppIn.boundary {S : Set ι} {x : RelChain K L R (n + 1)} (hx : SuppIn S x) :
    SuppIn S (RelChain.boundary R n x) := by
  classical
  have key : ∀ (c : RelCell K L (n + 1)) (r : R), (↑c.cell.1.1 : Set ι) ⊆ S →
      SuppIn S (RelChain.boundary R n (single c r)) := fun c r hc => by
    rw [RelChain.boundary_single]
    refine SuppIn.sum _ fun j _ => ?_
    intro d hd
    have hd' : d ∈ (RelChain.proj R L n (single (c.cell.face j) r)).support :=
      Finsupp.support_smul hd
    have hdc : d.cell = c.cell.face j := by
      by_contra hne
      rw [Finsupp.mem_support_iff, RelChain.proj_apply, Finsupp.single_eq_of_ne hne] at hd'
      exact hd' rfl
    rw [hdc]
    exact (Finset.coe_subset.mpr (RealizationCell.face_val_subset c.cell j)).trans hc
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum]
  exact SuppIn.sum _ fun c hc => key c (x c) (hx c hc)

variable (R) in
/-- The vanishing of `H_k` of the full subcomplex on `S`, relative to `L`, in terms of the chains
of `(K, L)` supported in `S`. -/
def ChainVanishing (S : Set ι) : ℕ → Prop
  | 0 => ∀ x : RelChain K L R 0, SuppIn S x →
      ∃ y : RelChain K L R 1, SuppIn S y ∧ RelChain.boundary R 0 y = x
  | k + 1 => ∀ x : RelChain K L R (k + 1), SuppIn S x → RelChain.boundary R k x = 0 →
      ∃ y : RelChain K L R (k + 2), SuppIn S y ∧ RelChain.boundary R (k + 1) y = x

end Support

section Restrict

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} (S : Set ι) {R : Type v} [Ring R] {n : ℕ}

theorem restrictIncl_mapsTo :
    ∀ ⦃s : Finset S⦄, s ∈ L.restrict S → s.image (restrictIncl K S) ∈ L := fun s hs => by
  rw [PreAbstractSimplicialComplex.mem_restrict_iff_map, Finset.map_eq_image] at hs
  exact hs

/-- The cell of `(K, L)` of a cell of `(K|S, L|S)`. -/
def restrictRelCell (c : RelCell (K.restrict S) (L.restrict S) n) : RelCell K L n :=
  ⟨c.cell.map (restrictIncl K S) (by simp), fun h => c.notMem (by
    rw [PreAbstractSimplicialComplex.mem_restrict_iff_map, Finset.map_eq_image]
    simpa [RealizationCell.map_face,
      TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply] using h)⟩

theorem restrictRelCell_val (c : RelCell (K.restrict S) (L.restrict S) n) :
    (restrictRelCell S c).cell.1.1 = c.cell.1.1.image Subtype.val := by
  simp only [restrictRelCell, RealizationCell.map_face,
    TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply]
  rfl

theorem restrictRelCell_injective :
    Function.Injective (restrictRelCell (K := K) (L := L) S (n := n)) := by
  intro c d h
  refine RelCell.ext (RealizationCell.ext ?_)
  have h' := congrArg (fun e : RelCell K L n => e.cell.1.1) h
  simp only [restrictRelCell_val] at h'
  exact Finset.image_injective Subtype.val_injective h'

/-- The cells of `(K, L)` with vertices in `S` are the cells of `(K|S, L|S)`. -/
theorem mem_range_restrictRelCell {d : RelCell K L n} (hd : (↑d.cell.1.1 : Set ι) ⊆ S) :
    d ∈ Set.range (restrictRelCell (K := K) (L := L) S) := by
  have : DecidablePred (· ∈ S) := Classical.decPred _
  let σ : Finset S := d.cell.1.1.subtype (· ∈ S)
  have hσ : σ.image Subtype.val = d.cell.1.1 := by
    simpa [Finset.map_eq_image] using Finset.subtype_map_of_mem fun v hv => hd hv
  have hmem : σ ∈ K.restrict S := by
    rw [mem_restrict_iff_image, hσ]
    exact d.cell.1.2
  have hcard : σ.card = n + 1 := by
    rw [← d.cell.2, ← hσ, Finset.card_image_of_injective _ Subtype.val_injective]
  refine ⟨⟨⟨⟨σ, hmem⟩, hcard⟩, fun h => d.notMem ?_⟩, RelCell.ext (RealizationCell.ext ?_)⟩
  · rw [PreAbstractSimplicialComplex.mem_restrict_iff_map, Finset.map_eq_image] at h
    have h2 : σ.image Subtype.val ∈ L := h
    rwa [hσ] at h2
  · rw [restrictRelCell_val]
    exact hσ

variable (R) in
/-- The inclusion `C(K|S, L|S) → C(K, L)`. -/
def restrictChainMap (n : ℕ) :
    RelChain (K.restrict S) (L.restrict S) R n →ₗ[R] RelChain K L R n :=
  RelChain.map R (restrictIncl K S) (restrictIncl_mapsTo S) n

theorem restrictChainMap_apply (x : RelChain (K.restrict S) (L.restrict S) R n) :
    restrictChainMap S R n x = Finsupp.mapDomain (restrictRelCell S) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, Finsupp.mapDomain_add]
  | single c r =>
    have hmono : StrictMonoOn (restrictIncl K S) (↑c.cell.1.1 : Set S) := by
      simpa using (Subtype.strictMono_coe _).strictMonoOn _
    rw [restrictChainMap, RelChain.map_single_of_strictMonoOn _ _ c hmono]
    change RelChain.proj R L n (single (restrictRelCell S c).cell r) = _
    rw [RelChain.proj_single_of_notMem (restrictRelCell S c).notMem, Finsupp.mapDomain_single]

theorem restrictChainMap_injective :
    Function.Injective (restrictChainMap (K := K) (L := L) S R n) := by
  intro x y h
  rw [restrictChainMap_apply, restrictChainMap_apply] at h
  exact Finsupp.mapDomain_injective (restrictRelCell_injective S) h

theorem suppIn_restrictChainMap (x : RelChain (K.restrict S) (L.restrict S) R n) :
    SuppIn S (restrictChainMap S R n x) := by
  classical
  rw [restrictChainMap_apply]
  intro d hd
  obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hd)
  rw [restrictRelCell_val, Finset.coe_image]
  rintro _ ⟨w, -, rfl⟩
  exact w.2

theorem exists_restrictChainMap_eq {y : RelChain K L R n} (hy : SuppIn S y) :
    ∃ x, restrictChainMap S R n x = y := by
  refine ⟨Finsupp.comapDomain (restrictRelCell S) y (restrictRelCell_injective S).injOn, ?_⟩
  rw [restrictChainMap_apply]
  exact Finsupp.mapDomain_comapDomain _ (restrictRelCell_injective S) y
    fun d hd => mem_range_restrictRelCell S (hy d hd)

theorem boundary_restrictChainMap (x : RelChain (K.restrict S) (L.restrict S) R (n + 1)) :
    RelChain.boundary R n (restrictChainMap S R (n + 1) x) =
      restrictChainMap S R n (RelChain.boundary R n x) :=
  LinearMap.congr_fun (RelChain.boundary_comp_map _ (restrictIncl_mapsTo S) n) x

/-- **The homology of the full subcomplex on `S` vanishes iff the chains of `(K, L)` supported in
`S` are exact in that degree.** -/
theorem subsingleton_homology_restrict_iff (k : ℕ) :
    Subsingleton ((relChainComplex (K.restrict S) (L.restrict S) R).homology k) ↔
      ChainVanishing (K := K) (L := L) R S k := by
  rcases k with _ | k
  · rw [subsingleton_homology_zero_iff]
    constructor
    · intro h x hx
      obtain ⟨x', rfl⟩ := exists_restrictChainMap_eq S hx
      obtain ⟨y', rfl⟩ := h x'
      exact ⟨_, suppIn_restrictChainMap S y', boundary_restrictChainMap S y'⟩
    · intro h x'
      obtain ⟨y, hy, hyx⟩ := h _ (suppIn_restrictChainMap S x')
      obtain ⟨y', rfl⟩ := exists_restrictChainMap_eq S hy
      rw [boundary_restrictChainMap] at hyx
      exact ⟨y', restrictChainMap_injective S hyx⟩
  · rw [subsingleton_homology_succ_iff]
    constructor
    · intro h x hx hcyc
      obtain ⟨x', rfl⟩ := exists_restrictChainMap_eq S hx
      rw [boundary_restrictChainMap, ← map_zero (restrictChainMap S R k)] at hcyc
      obtain ⟨y', rfl⟩ := h x' (restrictChainMap_injective S hcyc)
      exact ⟨_, suppIn_restrictChainMap S y', boundary_restrictChainMap S y'⟩
    · intro h x' hcyc
      obtain ⟨y, hy, hyx⟩ := h _ (suppIn_restrictChainMap S x')
        (by rw [boundary_restrictChainMap, hcyc, map_zero])
      obtain ⟨y', rfl⟩ := exists_restrictChainMap_eq S hy
      rw [boundary_restrictChainMap] at hyx
      exact ⟨y', restrictChainMap_injective S hyx⟩

end Restrict

section Vertices

variable {ι : Type u} {P : Type*} [Group P] [MulAction P ι] (Z Q : Subgroup P)

/-- The vertices `v` with `Q v ⊆ Z v`: their `Z`-orbits are the vertices of `K/Z` fixed by
`Q/Z`. -/
def qzVertices : Set ι :=
  {v | ∀ q ∈ Q, ∃ z ∈ Z, q • v = z • v}

/-- The isotropy group `Q_v = Q ∩ P_v`. -/
abbrev isoGroup (v : ι) : Subgroup P :=
  Q ⊓ MulAction.stabilizer P v

variable {Z Q}

theorem mem_fixedPoints_subgroup {H : Subgroup P} {v : ι} :
    v ∈ MulAction.fixedPoints H ι ↔ ∀ h ∈ H, h • v = v :=
  ⟨fun hv h hh => hv ⟨h, hh⟩, fun hv h => hv h h.2⟩

theorem fixedPoints_subset_qzVertices :
    (MulAction.fixedPoints Q ι : Set ι) ⊆ qzVertices Z Q := fun v hv q hq =>
  ⟨1, Z.one_mem, by rw [one_smul]; exact mem_fixedPoints_subgroup.mp hv q hq⟩

theorem fixedPoints_subset_fixedPoints_isoGroup (v : ι) :
    (MulAction.fixedPoints Q ι : Set ι) ⊆ MulAction.fixedPoints (isoGroup Q v) ι := fun _ hw =>
  mem_fixedPoints_subgroup.mpr fun h hh => mem_fixedPoints_subgroup.mp hw h hh.1

/-- Lemma 1(i): a vertex of `X` fixed by a nontrivial element of `Z` (of prime order) is fixed
by `Q`. -/
theorem mem_fixedPoints_of_smul_eq [hZ : Fact (Nat.card Z).Prime] {v : ι}
    (hv : v ∈ qzVertices Z Q) {z : P} (hz : z ∈ Z) (hz1 : z ≠ 1) (hzv : z • v = v) :
    v ∈ MulAction.fixedPoints Q ι := by
  have hall : ∀ z' ∈ Z, z' • v = v := by
    rcases ((MulAction.stabilizer P v).subgroupOf Z).eq_bot_or_eq_top_of_prime_card with h | h
    · exfalso
      have : (⟨z, hz⟩ : Z) ∈ (MulAction.stabilizer P v).subgroupOf Z := hzv
      rw [h, Subgroup.mem_bot] at this
      exact hz1 (congrArg Subtype.val this)
    · intro z' hz'
      have : (⟨z', hz'⟩ : Z) ∈ (MulAction.stabilizer P v).subgroupOf Z := h ▸ Subgroup.mem_top _
      exact this
  refine mem_fixedPoints_subgroup.mpr fun q hq => ?_
  obtain ⟨z', hz', hqz⟩ := hv q hq
  rw [hqz, hall z' hz']

/-- Lemma 1(iii): `K^{Q_v} ⊆ X`. -/
theorem fixedPoints_isoGroup_subset (hZQ : Z ≤ Q) {v : ι} (hv : v ∈ qzVertices Z Q) :
    (MulAction.fixedPoints (isoGroup Q v) ι : Set ι) ⊆ qzVertices Z Q := fun _ hw q hq => by
  obtain ⟨z, hz, hqz⟩ := hv q hq
  refine ⟨z, hz, ?_⟩
  have hmem : z⁻¹ * q ∈ isoGroup Q v :=
    ⟨Q.mul_mem (Q.inv_mem (hZQ hz)) hq, by
      change (z⁻¹ * q) • v = v
      rw [mul_smul, hqz, inv_smul_smul]⟩
  have := mem_fixedPoints_subgroup.mp hw _ hmem
  rw [mul_smul, inv_smul_eq_iff] at this
  exact this

/-- Lemma 1(iv): for vertices of `X` not fixed by `Q`, `Q_v ≤ Q_w` implies `Q_v = Q_w`. -/
theorem isoGroup_eq_of_le [Fact (Nat.card Z).Prime] (hZQ : Z ≤ Q) {v w : ι}
    (hv : v ∈ qzVertices Z Q) (hw : w ∈ qzVertices Z Q) (hwQ : w ∉ MulAction.fixedPoints Q ι)
    (hle : isoGroup Q v ≤ isoGroup Q w) : isoGroup Q v = isoGroup Q w := by
  refine le_antisymm hle fun q hq => ⟨hq.1, ?_⟩
  have hqw : q • w = w := hq.2
  obtain ⟨z, hz, hqz⟩ := hv q hq.1
  have hmem : z⁻¹ * q ∈ isoGroup Q v :=
    ⟨Q.mul_mem (Q.inv_mem (hZQ hz)) hq.1, by
      change (z⁻¹ * q) • v = v
      rw [mul_smul, hqz, inv_smul_smul]⟩
  have hzw : (z⁻¹ * q) • w = w := (hle hmem).2
  rw [mul_smul, hqw, inv_smul_eq_iff] at hzw
  by_cases hz1 : z = 1
  · change q • v = v
    rw [hqz, hz1, one_smul]
  · exact absurd (mem_fixedPoints_of_smul_eq hw hz hz1 hzw.symm) hwQ

end Vertices

section Faces

variable {ι : Type u} {P : Type*} [Group P] [MulAction P ι] {Z Q : Subgroup P}
  [Fact (Nat.card Z).Prime] {K : AbstractSimplicialComplex ι} [IsRegularAction K P]

/-- **Lemma 2 (no mixed faces)**, from condition (B) for `Z`: two vertices of `X` in a common
face, not fixed by `Q`, have the same isotropy group in `Q`. -/
theorem isoGroup_le_of_mem_face {s : Finset ι} (hs : s ∈ K) {v w : ι} (hvs : v ∈ s)
    (hws : w ∈ s) (hv : v ∈ qzVertices Z Q) (hvQ : v ∉ MulAction.fixedPoints Q ι)
    (hw : w ∈ qzVertices Z Q) : isoGroup Q v ≤ isoGroup Q w := by
  classical
  intro h hh
  refine ⟨hh.1, ?_⟩
  by_contra hne
  have hne : h • w ≠ w := hne
  obtain ⟨z, hz, hhz⟩ := hw h hh.1
  have hvw : v ≠ w := by
    rintro rfl
    exact hne hh.2
  have hhv : h • v = v := hh.2
  let f : ι → Z := fun u => if u = w then ⟨z, hz⟩ else 1
  have hf : ∀ u ∈ ({v, w} : Finset ι), (f u : P) • u ∈ s.image (h • ·) := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · simp only [f, hvw, ite_false, OneMemClass.coe_one, one_smul]
      exact Finset.mem_image.mpr ⟨u, hvs, hhv⟩
    · rw [Finset.mem_singleton.mp hu]
      simp only [f, ite_true]
      exact Finset.mem_image.mpr ⟨w, hws, hhz⟩
  obtain ⟨⟨z', hz'⟩, hz's⟩ := IsRegularAction.conditionB (K := K) Z
    (K.isRelLowerSet_faces.mem_of_le hs (by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hvs
      · rw [Finset.mem_singleton.mp hu]; exact hws) (Finset.insert_nonempty _ _))
    (IsSimplicialAction.image_smul_mem (K := K) h hs) f hf
  have h1 := hz's v (Finset.mem_insert_self _ _)
  have h2 := hz's w (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  simp only [f, hvw, ite_false, OneMemClass.coe_one, one_smul, ite_true] at h1 h2
  by_cases hz'1 : z' = 1
  · rw [hz'1, one_smul] at h2
    exact hne (hhz.trans h2.symm)
  · exact hvQ (mem_fixedPoints_of_smul_eq hv hz' hz'1 h1)

/-- The faces of `X` with a vertex `v` not fixed by `Q` lie in `K^{Q_v}`. -/
theorem face_subset_fixedPoints_isoGroup {s : Finset ι} (hs : s ∈ K)
    (hsX : (↑s : Set ι) ⊆ qzVertices Z Q) {v : ι} (hvs : v ∈ s)
    (hvQ : v ∉ MulAction.fixedPoints Q ι) :
    (↑s : Set ι) ⊆ MulAction.fixedPoints (isoGroup Q v) ι := fun _ hws =>
  mem_fixedPoints_subgroup.mpr fun _ hh =>
    (isoGroup_le_of_mem_face hs hvs hws (hsX hvs) hvQ (hsX hws) hh).2

end Faces

section Splitting

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {R : Type v} [Ring R]

omit [LinearOrder ι] in
theorem suppIn_filter_and (S : Set ι) {n : ℕ} (p : RelCell K L n → Prop)
    [DecidablePred fun c : RelCell K L n => p c ∧ (↑c.cell.1.1 : Set ι) ⊆ S]
    (x : RelChain K L R n) :
    SuppIn S (x.filter fun c => p c ∧ (↑c.cell.1.1 : Set ι) ⊆ S) := fun c hc => by
  rw [Finsupp.support_filter] at hc
  exact (Finset.mem_filter.mp hc).2.2

/-- A boundary of a chain whose boundary is supported in `S` is the boundary of a chain
supported in `S`, if the homology on `S` vanishes in that degree. -/
theorem ChainVanishing.exists_boundary_eq {S : Set ι} {k : ℕ}
    (h : ChainVanishing (K := K) (L := L) R S k) {x : RelChain K L R (k + 1)}
    (hx : SuppIn S (RelChain.boundary R k x)) :
    ∃ c : RelChain K L R (k + 1), SuppIn S c ∧
      RelChain.boundary R k c = RelChain.boundary R k x := by
  rcases k with _ | j
  · exact h _ hx
  · exact h _ hx (LinearMap.congr_fun (RelChain.boundary_boundary R j) x)

variable {P : Type*} [Group P] [MulAction P ι] [IsRegularAction K P] {Z Q : Subgroup P}
  [Fact (Nat.card Z).Prime]

/-- **Lemma 4**: if the homology of `(K^Q, L^Q)` and of the `(K^{Q_v}, L^{Q_v})` vanishes in
degrees `≤ n`, so does that of `(X, X ∩ L)`. A cycle of `X` splits into a part on `K^Q` and parts
on the `K^{Q_v}` (no face of `X` meets two of these outside `K^Q`). -/
theorem chainVanishing_qzVertices (hZQ : Z ≤ Q) (n : ℕ)
    (hQ : ∀ k ≤ n, ChainVanishing (K := K) (L := L) R (MulAction.fixedPoints Q ι) k)
    (hH : ∀ v ∈ qzVertices Z Q, v ∉ MulAction.fixedPoints Q ι → ∀ k ≤ n,
      ChainVanishing (K := K) (L := L) R (MulAction.fixedPoints (isoGroup Q v) ι) k) :
    ∀ k ≤ n, ChainVanishing (K := K) (L := L) R (qzVertices Z Q) k := by
  classical
  -- the decomposition of a chain of `X`
  have split : ∀ (k : ℕ) (z : RelChain K L R k), SuppIn (qzVertices Z Q) z →
      ∃ (T : Finset (Subgroup P)) (zQ : RelChain K L R k) (zH : Subgroup P → RelChain K L R k),
        z = zQ + ∑ H ∈ T, zH H ∧ SuppIn (MulAction.fixedPoints Q ι) zQ ∧
        (∀ H ∈ T, ∃ v ∈ qzVertices Z Q, v ∉ MulAction.fixedPoints Q ι ∧ H = isoGroup Q v) ∧
        (∀ H ∈ T, SuppIn (MulAction.fixedPoints H ι) (zH H)) ∧
        (∀ H ∈ T, ∀ c ∈ (zH H).support,
          ¬ (↑c.cell.1.1 : Set ι) ⊆ MulAction.fixedPoints Q ι) := by
    intro k z hz
    let FQ : Set ι := MulAction.fixedPoints Q ι
    let NF : RelCell K L k → Prop := fun c => ¬ (↑c.cell.1.1 : Set ι) ⊆ FQ
    have hex : ∀ c, NF c → ∃ v ∈ c.cell.1.1, v ∉ FQ := fun c hc => by
      by_contra h
      push Not at h
      exact hc fun v hv => h v hv
    let grp : RelCell K L k → Subgroup P := fun c =>
      if h : NF c then isoGroup Q (hex c h).choose else ⊤
    have hgrp_eq : ∀ c (h : NF c), grp c = isoGroup Q (hex c h).choose := fun c h => dite_eq_left h
    have hgrp : ∀ c ∈ z.support, ∀ h : NF c,
        (↑c.cell.1.1 : Set ι) ⊆ MulAction.fixedPoints (grp c) ι := fun c hc h => by
      rw [hgrp_eq c h]
      exact face_subset_fixedPoints_isoGroup c.cell.1.2 (hz c hc) (hex c h).choose_spec.1
        (hex c h).choose_spec.2
    let T := (z.support.filter NF).image grp
    have hT : ∀ H ∈ T, ∃ v ∈ qzVertices Z Q, v ∉ FQ ∧ H = isoGroup Q v := fun H hH => by
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hH
      have hc' := Finset.mem_filter.mp hc
      refine ⟨(hex c hc'.2).choose, hz c hc'.1 (hex c hc'.2).choose_spec.1,
        (hex c hc'.2).choose_spec.2, hgrp_eq c hc'.2⟩
    -- uniqueness of the group of a cell not in `K^Q`
    have huniq : ∀ H ∈ T, ∀ c ∈ z.support, NF c →
        (↑c.cell.1.1 : Set ι) ⊆ MulAction.fixedPoints H ι → H = grp c := by
      intro H hH c hc hNF hcH
      obtain ⟨v, hv, hvQ, rfl⟩ := hT H hH
      have hw := (hex c hNF).choose_spec
      have h1 : isoGroup Q v ≤ isoGroup Q (hex c hNF).choose := fun h hh =>
        ⟨hh.1, mem_fixedPoints_subgroup.mp (hcH hw.1) h hh⟩
      rw [isoGroup_eq_of_le hZQ hv (hz c hc hw.1) hw.2 h1, hgrp_eq c hNF]
    refine ⟨T, z.filter fun c => (↑c.cell.1.1 : Set ι) ⊆ FQ,
      fun H => z.filter fun c => NF c ∧ (↑c.cell.1.1 : Set ι) ⊆ MulAction.fixedPoints H ι,
      ?_, suppIn_filter FQ z, hT, fun H _ => suppIn_filter_and _ NF z, ?_⟩
    · ext c
      rw [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.filter_apply]
      by_cases hcQ : (↑c.cell.1.1 : Set ι) ⊆ FQ
      · rw [ite_eq_left hcQ]
        simp [NF, hcQ]
      · rw [ite_eq_right hcQ, zero_add]
        by_cases hcz : c ∈ z.support
        · have hmem : grp c ∈ T :=
            Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hcz, hcQ⟩)
          rw [Finset.sum_eq_single (grp c)]
          · rw [Finsupp.filter_apply, ite_eq_left ⟨hcQ, hgrp c hcz hcQ⟩]
          · intro H hH hne
            rw [Finsupp.filter_apply, ite_eq_right]
            rintro ⟨-, hcH⟩
            exact hne (huniq H hH c hcz hcQ hcH)
          · intro h
            exact absurd hmem h
        · rw [Finsupp.notMem_support_iff.mp hcz]
          refine (Finset.sum_eq_zero fun H _ => ?_).symm
          rw [Finsupp.filter_apply]
          split_ifs <;> simp [Finsupp.notMem_support_iff.mp hcz]
    · intro H _ c hc
      rw [Finsupp.support_filter] at hc
      exact (Finset.mem_filter.mp hc).2.1
  -- the group of a vertex not fixed by `Q`, through the groups of `T`
  have hgrpw : ∀ {v w : ι}, v ∈ qzVertices Z Q → w ∈ qzVertices Z Q →
      w ∉ MulAction.fixedPoints Q ι → w ∈ MulAction.fixedPoints (isoGroup Q v) ι →
      isoGroup Q v = isoGroup Q w := fun hv hw hwQ hvw =>
    isoGroup_eq_of_le hZQ hv hw hwQ fun h hh => ⟨hh.1, mem_fixedPoints_subgroup.mp hvw h hh⟩
  intro k hk
  rcases k with _ | k
  · intro z hz
    obtain ⟨T, zQ, zH, rfl, hzQ, hT, hzH, -⟩ := split 0 z hz
    obtain ⟨yQ, hyQ, hyQz⟩ := hQ 0 hk zQ hzQ
    have hy : ∀ H ∈ T, ∃ y : RelChain K L R 1, SuppIn (qzVertices Z Q) y ∧
        RelChain.boundary R 0 y = zH H := fun H hHT => by
      obtain ⟨v, hv, hvQ, rfl⟩ := hT H hHT
      obtain ⟨y, hy, hyz⟩ := hH v hv hvQ 0 hk (zH _) (hzH _ hHT)
      exact ⟨y, hy.mono (fixedPoints_isoGroup_subset hZQ hv), hyz⟩
    choose! y hyX hyz using hy
    refine ⟨yQ + ∑ H ∈ T, y H, (hyQ.mono fixedPoints_subset_qzVertices).add (SuppIn.sum _ hyX),
      ?_⟩
    rw [map_add, map_sum, hyQz, Finset.sum_congr rfl hyz]
  · intro z hz hcyc
    obtain ⟨T, zQ, zH, rfl, hzQ, hT, hzH, hNF⟩ := split (k + 1) z hz
    -- the boundary of each part off `K^Q` lies in `K^Q`
    have hbd : ∀ H ∈ T, SuppIn (MulAction.fixedPoints Q ι) (RelChain.boundary R k (zH H)) := by
      intro H hH τ hτ
      by_contra hτQ
      obtain ⟨w, hwτ, hwQ⟩ : ∃ w ∈ τ.cell.1.1, w ∉ MulAction.fixedPoints Q ι := by
        by_contra h
        push Not at h
        exact hτQ fun v hv => h v hv
      have hτH := (hzH H hH).boundary τ hτ
      obtain ⟨v, hv, hvQ, rfl⟩ := hT H hH
      have hwX := fixedPoints_isoGroup_subset hZQ hv (hτH hwτ)
      have hval := congrArg (· τ) hcyc
      simp only [map_add, map_sum, Finsupp.add_apply, Finsupp.finsetSum_apply,
        Finsupp.coe_zero, Pi.zero_apply] at hval
      have h0 : (RelChain.boundary R k zQ) τ = 0 := by
        by_contra h
        exact hτQ (hzQ.boundary τ (Finsupp.mem_support_iff.mpr h))
      rw [h0, zero_add, Finset.sum_eq_single (isoGroup Q v)] at hval
      · exact Finsupp.mem_support_iff.mp hτ hval
      · intro H' hH' hne
        by_contra h
        obtain ⟨v', hv', hv'Q, rfl⟩ := hT H' hH'
        have hτH' := (hzH _ hH').boundary τ (Finsupp.mem_support_iff.mpr h)
        exact hne ((hgrpw hv' hwX hwQ (hτH' hwτ)).trans
          (hgrpw hv hwX hwQ (hτH hwτ)).symm)
      · intro h
        exact absurd hH h
    -- correct each part by a chain on `K^Q`, then it bounds on `K^{Q_v}`
    have hc : ∀ H ∈ T, ∃ c : RelChain K L R (k + 1), ∃ w : RelChain K L R (k + 2),
        SuppIn (MulAction.fixedPoints Q ι) c ∧
          RelChain.boundary R k c = RelChain.boundary R k (zH H) ∧
          SuppIn (qzVertices Z Q) w ∧ RelChain.boundary R (k + 1) w = zH H - c := by
      intro H hHT
      obtain ⟨c, hc, hcz⟩ := (hQ k (by omega)).exists_boundary_eq (hbd H hHT)
      obtain ⟨v, hv, hvQ, rfl⟩ := hT H hHT
      obtain ⟨w, hw, hwz⟩ := hH v hv hvQ (k + 1) hk (zH _ - c)
        ((hzH _ hHT).sub (hc.mono (fixedPoints_subset_fixedPoints_isoGroup v)))
        (by rw [map_sub, hcz, sub_self])
      exact ⟨c, w, hc, hcz, hw.mono (fixedPoints_isoGroup_subset hZQ hv), hwz⟩
    choose! c w hcQ hcz hwX hwz using hc
    -- what remains is a cycle on `K^Q`
    obtain ⟨wQ, hwQ, hwQz⟩ := hQ (k + 1) hk (zQ + ∑ H ∈ T, c H)
      (hzQ.add (SuppIn.sum _ hcQ)) (by
        rw [map_add, map_sum, Finset.sum_congr rfl hcz, ← map_sum, ← map_add]
        exact hcyc)
    refine ⟨wQ + ∑ H ∈ T, w H, (hwQ.mono fixedPoints_subset_qzVertices).add (SuppIn.sum _ hwX),
      ?_⟩
    rw [map_add, map_sum, hwQz, Finset.sum_congr rfl hwz, Finset.sum_sub_distrib]
    abel

end Splitting

section RestrictAction

variable {ι : Type u} {G : Type*} [Group G] [MulAction G ι] {S : Set ι} [MulAction G S]
  (hsmul : ∀ (g : G) (v : S), ((g • v : S) : ι) = g • (v : ι))

omit [MulAction G ι] [MulAction G S] in
/-- Faces of a full subcomplex, through the inclusion. -/
theorem mem_restrict_iff_map' (K : AbstractSimplicialComplex ι) (σ : Finset S) :
    σ ∈ K.restrict S ↔ σ.map (Function.Embedding.subtype _) ∈ K := by
  rw [← mem_toPreAbstractSimplicialComplex, restrict_toPreAbstractSimplicialComplex,
    PreAbstractSimplicialComplex.mem_restrict_iff_map, mem_toPreAbstractSimplicialComplex]

include hsmul in
theorem map_smul_restrict (g : G) (s : Finset S) :
    (s.map ⟨(g • ·), MulAction.injective g⟩).map (Function.Embedding.subtype _) =
      (s.map (Function.Embedding.subtype _)).map ⟨(g • ·), MulAction.injective g⟩ := by
  rw [Finset.map_map, Finset.map_map]
  congr 1
  exact Function.Embedding.ext fun v => hsmul g v

include hsmul in
/-- A regular action restricts to the full subcomplex on an invariant set of vertices. -/
theorem isRegularAction_restrict (K : AbstractSimplicialComplex ι) [IsRegularAction K G] :
    IsRegularAction (K.restrict S) G where
  smul_mem g s hs := by
    rw [mem_restrict_iff_map'] at hs ⊢
    rw [map_smul_restrict hsmul]
    exact IsSimplicialAction.smul_mem (K := K) g hs
  conditionB H := by
    classical
    intro s hs t ht f hf
    rw [mem_restrict_iff_map'] at hs ht
    let f' : ι → H := fun x => if h : x ∈ S then f ⟨x, h⟩ else 1
    have hf' : ∀ x ∈ s.map (Function.Embedding.subtype _), (f' x : G) • x ∈
        t.map (Function.Embedding.subtype _) := by
      intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
      simp only [Function.Embedding.subtype_apply, f', v.2, dite_true]
      exact Finset.mem_map.mpr ⟨_, hf v hv, hsmul _ v⟩
    obtain ⟨h, hh⟩ := IsRegularAction.conditionB (K := K) H hs ht f' hf'
    refine ⟨h, fun v hv => Subtype.ext ?_⟩
    have := hh v (Finset.mem_map_of_mem _ hv)
    simp only [f', v.2, dite_true] at this
    rw [hsmul, hsmul]
    exact this

include hsmul in
/-- An invariant subcomplex restricts to an invariant subcomplex. -/
theorem isInvariant_restrict (L : PreAbstractSimplicialComplex ι) [IsInvariant L G] :
    IsInvariant (L.restrict S) G where
  smul_mem g s hs := by
    rw [PreAbstractSimplicialComplex.mem_restrict_iff_map] at hs ⊢
    rw [map_smul_restrict hsmul]
    exact IsInvariant.smul_mem g hs

end RestrictAction

section QZAction

variable {ι : Type u} {P : Type*} [Group P] [MulAction P ι] (Z Q : Subgroup P) [Z.Normal]

theorem smul_mem_qzVertices (z : Z) {v : ι} (hv : v ∈ qzVertices Z Q) :
    (z : P) • v ∈ qzVertices Z Q := fun q hq => by
  obtain ⟨z₁, hz₁, h⟩ := hv q hq
  refine ⟨q * z * q⁻¹ * z₁ * (z : P)⁻¹, ?_, ?_⟩
  · exact Z.mul_mem (Z.mul_mem ((inferInstance : Z.Normal).conj_mem _ z.2 q) hz₁)
      (Z.inv_mem z.2)
  · calc q • (z : P) • v = (q * z * q⁻¹) • q • v := by
          rw [← mul_smul, ← mul_smul, inv_mul_cancel_right]
      _ = (q * z * q⁻¹) • z₁ • v := by rw [h]
      _ = (q * z * q⁻¹ * z₁ * (z : P)⁻¹) • (z : P) • v := by
          rw [← mul_smul, ← mul_smul, inv_mul_cancel_right]

/-- `Z` acts on the vertices `v` with `Q v ⊆ Z v`. -/
instance qzMulAction : MulAction Z (qzVertices (ι := ι) Z Q) where
  smul := fun (z : Z) (v : qzVertices (ι := ι) Z Q) =>
    ⟨(z : P) • (v : ι), smul_mem_qzVertices Z Q z v.2⟩
  one_smul v := Subtype.ext (one_smul P (v : ι))
  mul_smul z z' v := Subtype.ext (mul_smul (z : P) (z' : P) (v : ι))

theorem coe_qz_smul (z : Z) (v : qzVertices (ι := ι) Z Q) :
    ((z • v : qzVertices (ι := ι) Z Q) : ι) = (z : P) • (v : ι) :=
  rfl

end QZAction

section Identifications

/-- Vanishing homology is invariant under isomorphisms of chain complexes. -/
theorem subsingleton_homology_of_iso {R : Type*} [Ring R] {C₁ C₂ : ChainComplex (ModuleCat R) ℕ}
    (e : C₁ ≅ C₂) (i : ℕ) (h : Subsingleton (C₁.homology i)) : Subsingleton (C₂.homology i) := by
  have h' : Subsingleton
      ((HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.down ℕ) i).obj C₁) := h
  exact ((HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.down ℕ) i).mapIso
    e).toLinearEquiv.toEquiv.symm.subsingleton

variable {ι : Type u} {G : Type*} [Group G] [MulAction G ι]

/-- Faces of `L/G` as images of faces of `L`. -/
theorem mem_preQuotient_iff_image [DecidableEq (MulAction.orbitRel.Quotient G ι)]
    {M : PreAbstractSimplicialComplex ι} {s : Finset (MulAction.orbitRel.Quotient G ι)} :
    s ∈ preQuotient G M ↔ ∃ σ ∈ M, σ.image (orbitQuotMk G) = s := by
  rw [mem_preQuotient_iff]
  exact exists_congr fun σ => and_congr_right fun _ => by rw [← Finset.coe_inj, Finset.coe_image]

variable {P : Type*} [Group P] [MulAction P ι] (Z : Subgroup P) [Z.Normal]

/-- The faces of `(M/Z)/(P/Z)` are the faces of `M/P`. -/
theorem mem_preQuotient_preQuotient_iff
    [DecidableEq (MulAction.orbitRel.Quotient Z ι)]
    [DecidableEq (MulAction.orbitRel.Quotient (P ⧸ Z) (MulAction.orbitRel.Quotient Z ι))]
    [DecidableEq (MulAction.orbitRel.Quotient P ι)] (M : PreAbstractSimplicialComplex ι)
    (s : Finset (MulAction.orbitRel.Quotient (P ⧸ Z) (MulAction.orbitRel.Quotient Z ι))) :
    s ∈ preQuotient (P ⧸ Z) (preQuotient Z M) ↔
      s.map (quotientQuotientEquiv ι Z).toEmbedding ∈ preQuotient P M := by
  rw [mem_preQuotient_iff_image, mem_preQuotient_iff_image, Finset.map_eq_image]
  constructor
  · rintro ⟨s', hs', rfl⟩
    obtain ⟨σ, hσ, rfl⟩ := mem_preQuotient_iff_image.mp hs'
    refine ⟨σ, hσ, ?_⟩
    rw [Finset.image_image, Finset.image_image]
    rfl
  · rintro ⟨σ, hσ, hσs⟩
    refine ⟨σ.image (orbitQuotMk Z), mem_preQuotient_iff_image.mpr ⟨σ, hσ, rfl⟩, ?_⟩
    have := congrArg (Finset.image (quotientQuotientEquiv ι Z).symm) hσs
    rw [Finset.image_image, Finset.image_image, Equiv.coe_toEmbedding,
      Equiv.symm_comp_self, Finset.image_id] at this
    rw [← this, Finset.image_image]
    rfl

/-- `L/Z` is invariant under `P/Z`. -/
instance isInvariant_preQuotient [DecidableEq (MulAction.orbitRel.Quotient Z ι)]
    (M : PreAbstractSimplicialComplex ι) [IsInvariant M P] :
    IsInvariant (preQuotient Z M) (P ⧸ Z) where
  smul_mem q s hs := by
    classical
    obtain ⟨σ, hσ, rfl⟩ := mem_preQuotient_iff_image.mp hs
    refine mem_preQuotient_iff_image.mpr ⟨σ.image (q.out • ·),
      IsInvariant.image_smul_mem q.out hσ, ?_⟩
    rw [Finset.map_eq_image, Finset.image_image, Finset.image_image]
    congr 1
    funext v
    exact (smul_orbitQuotMk Z q v).symm

/-- `(K/G')/(G/G') ≅ K/G` for pairs. -/
def relChainComplexQuotientQuotientIsoRel [LinearOrder (MulAction.orbitRel.Quotient Z ι)]
    [LinearOrder (MulAction.orbitRel.Quotient (P ⧸ Z) (MulAction.orbitRel.Quotient Z ι))]
    [LinearOrder (MulAction.orbitRel.Quotient P ι)] (R : Type v) [Ring R]
    (K : AbstractSimplicialComplex ι) (L : PreAbstractSimplicialComplex ι) :
    relChainComplex ((K.quotient Z).quotient (P ⧸ Z)) (preQuotient (P ⧸ Z) (preQuotient Z L)) R ≅
      relChainComplex (K.quotient P) (preQuotient P L) R :=
  relChainComplexIsoOfEquiv R _ _ _ _ (quotientQuotientEquiv ι Z)
    (fun s => by
      classical
      exact mem_quotient_quotient_iff Z s)
    (mem_preQuotient_preQuotient_iff Z L)

end Identifications

section QZIdentifications

variable {ι : Type u} {P : Type*} [Group P] [MulAction P ι] {Z Q : Subgroup P} [Z.Normal]

/-- `X^Z = K^Q` on vertices. -/
def qzFixedEquiv (hZQ : Z ≤ Q) :
    MulAction.fixedPoints Z (qzVertices (ι := ι) Z Q) ≃ MulAction.fixedPoints Q ι where
  toFun v := ⟨v.1.1, mem_fixedPoints_subgroup.mpr fun q hq => by
    obtain ⟨z, hz, h⟩ := v.1.2 q hq
    rw [h]
    exact congrArg Subtype.val (v.2 ⟨z, hz⟩)⟩
  invFun w := ⟨⟨w.1, fixedPoints_subset_qzVertices w.2⟩, fun z =>
    Subtype.ext (mem_fixedPoints_subgroup.mp w.2 z (hZQ z.2))⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem map_qzFixedEquiv (hZQ : Z ≤ Q)
    (s : Finset (MulAction.fixedPoints Z (qzVertices (ι := ι) Z Q))) :
    (s.map (qzFixedEquiv hZQ).toEmbedding).map (Function.Embedding.subtype _) =
      (s.map (Function.Embedding.subtype _)).map (Function.Embedding.subtype _) := by
  rw [Finset.map_map, Finset.map_map]
  rfl

/-- The faces of `X^Z` are those of `K^Q`. -/
theorem mem_fixedComplex_qz_iff (hZQ : Z ≤ Q) (K : AbstractSimplicialComplex ι)
    (s : Finset (MulAction.fixedPoints Z (qzVertices (ι := ι) Z Q))) :
    s ∈ fixedComplex Z (K.restrict (qzVertices Z Q)) ↔
      s.map (qzFixedEquiv hZQ).toEmbedding ∈ fixedComplex Q K := by
  rw [mem_fixedComplex_iff, mem_fixedComplex_iff, mem_restrict_iff_map', map_qzFixedEquiv]

/-- The faces of `(X ∩ L)^Z` are those of `L^Q`. -/
theorem mem_preFixedComplex_qz_iff (hZQ : Z ≤ Q) (L : PreAbstractSimplicialComplex ι)
    (s : Finset (MulAction.fixedPoints Z (qzVertices (ι := ι) Z Q))) :
    s ∈ preFixedComplex Z (L.restrict (qzVertices Z Q)) ↔
      s.map (qzFixedEquiv hZQ).toEmbedding ∈ preFixedComplex Q L := by
  rw [preFixedComplex, PreAbstractSimplicialComplex.mem_restrict_iff_map,
    PreAbstractSimplicialComplex.mem_restrict_iff_map, preFixedComplex,
    PreAbstractSimplicialComplex.mem_restrict_iff_map, map_qzFixedEquiv]

variable (Rb : Subgroup (P ⧸ Z))

/-- The preimage of a subgroup of `P/Z`. -/
abbrev preimageQ : Subgroup P :=
  Rb.comap (QuotientGroup.mk' Z)

theorem le_preimageQ : Z ≤ preimageQ Rb := fun z hz => by
  change (QuotientGroup.mk' Z) z ∈ Rb
  have h1 : (QuotientGroup.mk' Z) z = 1 := (QuotientGroup.eq_one_iff z).mpr hz
  rw [h1]
  exact Rb.one_mem

variable {Rb}

theorem fixed_of_mem_qzVertices {u : ι} (hu : u ∈ qzVertices Z (preimageQ Rb)) :
    orbitQuotMk Z u ∈ MulAction.fixedPoints Rb (MulAction.orbitRel.Quotient Z ι) := by
  rintro ⟨r, hr⟩
  obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective r
  obtain ⟨z, hz, h⟩ := hu q hr
  change (q : P ⧸ Z) • orbitQuotMk Z u = orbitQuotMk Z u
  rw [quotientGroup_smul_orbitQuotMk, h]
  exact (orbitQuotMk_eq_iff Z).mpr ⟨⟨z, hz⟩, rfl⟩

theorem mem_qzVertices_of_fixed {u : ι}
    (hu : orbitQuotMk Z u ∈ MulAction.fixedPoints Rb (MulAction.orbitRel.Quotient Z ι)) :
    u ∈ qzVertices Z (preimageQ Rb) := fun q hq => by
  have := hu ⟨(q : P ⧸ Z), hq⟩
  change (q : P ⧸ Z) • orbitQuotMk Z u = orbitQuotMk Z u at this
  rw [quotientGroup_smul_orbitQuotMk] at this
  obtain ⟨z, hz⟩ := (orbitQuotMk_eq_iff Z).mp this
  exact ⟨z, z.2, hz.symm⟩

variable (Rb) in
/-- **`X/Z ≅ (K/Z)^{Q/Z}`** on vertices: a `Z`-orbit of `K/Z` is fixed by `Q/Z` iff its vertices
lie in `X`. -/
def qzQuotientEquiv :
    MulAction.orbitRel.Quotient Z (qzVertices (ι := ι) Z (preimageQ Rb)) ≃
      MulAction.fixedPoints Rb (MulAction.orbitRel.Quotient Z ι) :=
  Equiv.ofBijective
    (Quotient.lift (fun v => ⟨orbitQuotMk Z (v : ι), fixed_of_mem_qzVertices v.2⟩)
      fun v w ⟨z, hz⟩ => Subtype.ext (Quotient.sound
        (show MulAction.orbitRel Z ι (v : ι) (w : ι) from ⟨z, congrArg Subtype.val hz⟩)))
    ⟨fun a b hab => by
      induction a using Quotient.inductionOn' with | h v =>
      induction b using Quotient.inductionOn' with | h w =>
      obtain ⟨z, hz⟩ := (orbitQuotMk_eq_iff Z).mp (congrArg Subtype.val hab)
      exact Quotient.sound (show MulAction.orbitRel Z _ v w from ⟨z, Subtype.ext hz⟩),
    fun x => by
      obtain ⟨x, hx⟩ := x
      induction x using Quotient.inductionOn' with | h u =>
      exact ⟨Quotient.mk'' ⟨u, mem_qzVertices_of_fixed hx⟩, rfl⟩⟩

theorem coe_qzQuotientEquiv_mk (v : qzVertices (ι := ι) Z (preimageQ Rb)) :
    (qzQuotientEquiv Rb (orbitQuotMk Z v) : MulAction.orbitRel.Quotient Z ι) =
      orbitQuotMk Z (v : ι) :=
  rfl

/-- The faces of `(M ∩ X)/Z` are those of `(M/Z)^{Q/Z}`. -/
theorem mem_preQuotient_restrict_iff (M : PreAbstractSimplicialComplex ι)
    (s : Finset (MulAction.orbitRel.Quotient Z (qzVertices (ι := ι) Z (preimageQ Rb)))) :
    s ∈ preQuotient Z (M.restrict (qzVertices Z (preimageQ Rb))) ↔
      (s.map (qzQuotientEquiv Rb).toEmbedding).map (Function.Embedding.subtype _) ∈
        preQuotient Z M := by
  classical
  have hcomp : ∀ σ : Finset (qzVertices (ι := ι) Z (preimageQ Rb)),
      ((σ.image (orbitQuotMk Z)).map (qzQuotientEquiv Rb).toEmbedding).map
        (Function.Embedding.subtype _) = (σ.map (Function.Embedding.subtype _)).image
          (orbitQuotMk Z) := fun σ => by
    simp only [Finset.map_eq_image, Finset.image_image]
    rfl
  rw [mem_preQuotient_iff_image, mem_preQuotient_iff_image]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨_, (PreAbstractSimplicialComplex.mem_restrict_iff_map _ _ σ).mp hσ, (hcomp σ).symm⟩
  · rintro ⟨τ, hτ, hτs⟩
    have hX : ∀ u ∈ τ, u ∈ qzVertices Z (preimageQ Rb) := fun u hu => by
      have : orbitQuotMk Z u ∈ (s.map (qzQuotientEquiv Rb).toEmbedding).map
          (Function.Embedding.subtype _) := hτs ▸ Finset.mem_image_of_mem _ hu
      obtain ⟨x, -, hx⟩ := Finset.mem_map.mp this
      exact mem_qzVertices_of_fixed (hx ▸ x.2)
    have : DecidablePred (· ∈ qzVertices (ι := ι) Z (preimageQ Rb)) := Classical.decPred _
    let σ := τ.subtype (· ∈ qzVertices (ι := ι) Z (preimageQ Rb))
    have hστ : σ.map (Function.Embedding.subtype _) = τ := Finset.subtype_map_of_mem hX
    refine ⟨σ, ?_, ?_⟩
    · rw [PreAbstractSimplicialComplex.mem_restrict_iff_map, hστ]
      exact hτ
    · apply Finset.map_injective (qzQuotientEquiv Rb).toEmbedding
      apply Finset.map_injective (Function.Embedding.subtype _)
      rw [hcomp, hστ, hτs]

end QZIdentifications

section PGroup

/-- Vanishing homology does not depend on the vertex order. -/
theorem subsingleton_homology_order_switch {κ : Type u} (o₁ o₂ : LinearOrder κ)
    (K : AbstractSimplicialComplex κ) (L : PreAbstractSimplicialComplex κ) {R : Type v} [Ring R]
    (i : ℕ) (h : Subsingleton ((@relChainComplex κ K L o₁ R _).homology i)) :
    Subsingleton ((@relChainComplex κ K L o₂ R _).homology i) :=
  subsingleton_homology_of_iso (@relChainComplexIsoOfEquiv κ κ o₁ o₂ R _ K L K L (Equiv.refl κ)
    (fun s => by simp) (fun s => by simp)) i h

/-- For the trivial group, `L/G` corresponds to `L`. -/
theorem mem_preQuotient_trivial_iff {ι : Type u} {G : Type*} [Group G] [MulAction G ι]
    [Subsingleton G] (M : PreAbstractSimplicialComplex ι)
    (s : Finset (MulAction.orbitRel.Quotient G ι)) :
    s ∈ preQuotient G M ↔ s.map (trivialOrbitEquiv (G := G)).toEmbedding ∈ M := by
  classical
  rw [mem_preQuotient_iff_image, Finset.map_eq_image]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    rw [Finset.image_image]
    have : (⇑(trivialOrbitEquiv (G := G)).toEmbedding ∘ orbitQuotMk G : ι → ι) = id :=
      funext fun _ => rfl
    rw [this, Finset.image_id]
    exact hσ
  · intro hs
    refine ⟨_, hs, ?_⟩
    rw [Finset.image_image]
    have : ((orbitQuotMk G : ι → _) ∘ ⇑(trivialOrbitEquiv (G := G)).toEmbedding) = id :=
      funext fun q => (trivialOrbitEquiv (G := G)).symm_apply_apply q
    rw [this, Finset.image_id]

/-- **Theorem III.5.5 for `p`-groups** (Bredon, p. 132): if `H_i(K^R, L^R; 𝔽_p) = 0` for `i ≤ n`
and every subgroup `R` of the `p`-group `P`, then `H_i(K/P, L/P; 𝔽_p) = 0` for `i ≤ n`. By
induction on `|P|`, with `Z ⊴ P` of order `p`: for `Q/Z ≤ P/Z`, `(K/Z)^{Q/Z} = X/Z` and the
prime-order case applies to `Z` acting on `X`, by Lemma 4 and `X^Z = K^Q`; then
`K/P ≅ (K/Z)/(P/Z)`. Vertex orders are arbitrary. -/
theorem quotient_subsingleton_homology_of_isPGroup {p : ℕ} [Fact p.Prime] (m : ℕ) :
    ∀ {P : Type*} [Group P] [Finite P], Nat.card P = m → IsPGroup p P →
    ∀ {ι : Type u} [LinearOrder ι] [MulAction P ι] (K : AbstractSimplicialComplex ι)
      [IsRegularAction K P] (L : PreAbstractSimplicialComplex ι) [IsInvariant L P],
      L ≤ K.toPreAbstractSimplicialComplex →
      ∀ [LinearOrder (MulAction.orbitRel.Quotient P ι)] (n : ℕ),
      (∀ R : Subgroup P, ∀ i ≤ n, Subsingleton
        ((relChainComplex (fixedComplex R K) (preFixedComplex R L) (ZMod p)).homology i)) →
      ∀ i ≤ n, Subsingleton
        ((relChainComplex (K.quotient P) (preQuotient P L) (ZMod p)).homology i) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro P _ _ hm hP ι oι _ K _ L _ hLK oQ n hyp i hi
  rcases subsingleton_or_nontrivial P with hsub | hnt
  · have h0 := subsingleton_homology_of_iso
      (relChainComplexFixedTrivialIso (G := (⊥ : Subgroup P)) K L (ZMod p)) i (hyp ⊥ i hi)
    exact subsingleton_homology_of_iso (relChainComplexIsoOfEquiv (ZMod p) (K.quotient P)
      (preQuotient P L) K L (trivialOrbitEquiv (G := P)) mem_quotient_trivial_iff
      (mem_preQuotient_trivial_iff L)).symm i h0
  obtain ⟨Z, hZn, hZp⟩ := exists_normal_subgroup_card_eq_prime hP
  have : Fact (Nat.card Z).Prime := hZp ▸ inferInstance
  let oZ : LinearOrder (MulAction.orbitRel.Quotient Z ι) := orbitQuotientLinearOrder Z ι
  let oPZ : LinearOrder (MulAction.orbitRel.Quotient (P ⧸ Z) (MulAction.orbitRel.Quotient Z ι)) :=
    orbitQuotientLinearOrder _ _
  -- the hypothesis for `P/Z` acting on `(K/Z, L/Z)`
  have hypZ : ∀ Rb : Subgroup (P ⧸ Z), ∀ i ≤ n, Subsingleton ((relChainComplex
      (fixedComplex Rb (K.quotient Z)) (preFixedComplex Rb (preQuotient Z L)) (ZMod p)).homology
        i) := by
    intro Rb i hi
    have hZQ := le_preimageQ Rb
    let X₀ := qzVertices (ι := ι) Z (preimageQ Rb)
    have hX := chainVanishing_qzVertices (K := K) (L := L) (R := ZMod p) hZQ n
      (fun k hk => (subsingleton_homology_restrict_iff _ k).mp (hyp _ k hk))
      (fun v _ _ k hk => (subsingleton_homology_restrict_iff _ k).mp (hyp _ k hk))
    have hXs : ∀ k ≤ n, Subsingleton ((relChainComplex (K.restrict X₀) (L.restrict X₀)
        (ZMod p)).homology k) :=
      fun k hk => (subsingleton_homology_restrict_iff _ k).mpr (hX k hk)
    -- `Z` acting on `X`, with an orbit-compatible order
    obtain ⟨o₁, o₂, ho, hKL⟩ : ∃ (o₁ : LinearOrder X₀)
        (o₂ : LinearOrder (MulAction.orbitRel.Quotient Z X₀)), @IsOrbitOrder Z X₀ _ _ o₁ o₂ ∧
        ∀ k ≤ n, Subsingleton ((@relChainComplex X₀ (K.restrict X₀) (L.restrict X₀) o₁
          (ZMod p) _).homology k) :=
      ⟨orbitLinearOrder Z X₀, orbitQuotientLinearOrder Z X₀, isOrbitOrder_orbitLinearOrder Z X₀,
        fun k hk => subsingleton_homology_order_switch _ _ _ _ k (hXs k hk)⟩
    have : IsRegularAction (K.restrict X₀) Z :=
      isRegularAction_restrict (fun z v => coe_qz_smul Z (preimageQ Rb) z v) K
    have : IsInvariant (L.restrict X₀) Z :=
      isInvariant_restrict (fun z v => coe_qz_smul Z (preimageQ Rb) z v) L
    have hLKX : L.restrict X₀ ≤ (K.restrict X₀).toPreAbstractSimplicialComplex := fun s hs =>
      (mem_restrict_iff_map' K s).mpr
        (hLK ((PreAbstractSimplicialComplex.mem_restrict_iff_map _ _ s).mp hs))
    have hF : ∀ k ≤ n, Subsingleton ((relChainComplex (fixedComplex Z (K.restrict X₀))
        (preFixedComplex Z (L.restrict X₀)) (ZMod p)).homology k) :=
      fun k hk => subsingleton_homology_of_iso (relChainComplexIsoOfEquiv (ZMod p) _ _ _ _
        (qzFixedEquiv hZQ) (mem_fixedComplex_qz_iff hZQ K)
        (mem_preFixedComplex_qz_iff hZQ L)).symm k (hyp _ k hk)
    have hq := quotient_subsingleton_homology_of_card_eq_prime (K := K.restrict X₀)
      (L := L.restrict X₀) (G := Z) hLKX hZp n hKL hF i hi
    refine subsingleton_homology_of_iso (relChainComplexIsoOfEquiv (ZMod p) _ _ _ _
      (qzQuotientEquiv Rb) (fun s => ?_) (fun s => ?_)) i hq
    · have h1 : ∀ t, t ∈ (K.restrict X₀).quotient Z ↔
          t ∈ preQuotient Z (K.toPreAbstractSimplicialComplex.restrict X₀) := fun t => by
        rw [← restrict_toPreAbstractSimplicialComplex, preQuotient_self,
          mem_toPreAbstractSimplicialComplex]
      have h2 : ∀ t, t ∈ K.quotient Z ↔ t ∈ preQuotient Z K.toPreAbstractSimplicialComplex :=
        fun t => by rw [preQuotient_self, mem_toPreAbstractSimplicialComplex]
      rw [mem_fixedComplex_iff, h1, h2]
      exact mem_preQuotient_restrict_iff K.toPreAbstractSimplicialComplex s
    · rw [preFixedComplex, PreAbstractSimplicialComplex.mem_restrict_iff_map]
      exact mem_preQuotient_restrict_iff L s
  have hcard : Nat.card (P ⧸ Z) < m := by
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup Z
    rw [hZp, ← hm] at *
    have hpos : 0 < Nat.card (P ⧸ Z) := Nat.card_pos
    have := (Fact.out : p.Prime).one_lt
    nlinarith
  have hLK' : preQuotient Z L ≤ (K.quotient Z).toPreAbstractSimplicialComplex := by
    rw [← preQuotient_self]
    exact preQuotient_mono hLK
  have hGZ := @ih _ hcard (P ⧸ Z) _ _ rfl (hP.to_quotient Z) _ oZ _ (K.quotient Z)
    (isRegularAction_quotient Z) (preQuotient Z L) (isInvariant_preQuotient Z L) hLK' oPZ n hypZ
    i hi
  exact subsingleton_homology_of_iso (relChainComplexQuotientQuotientIsoRel Z (ZMod p) K L) i hGZ

end PGroup

section FiniteGroup

variable {ι : Type u} [LinearOrder ι] {K : AbstractSimplicialComplex ι}
  {L : PreAbstractSimplicialComplex ι} {G : Type*} [Group G] [MulAction G ι]

/-- The fixed complex of a subgroup `R` of a subgroup `P` is that of its image in `G`. -/
theorem subsingleton_homology_fixed_map (P : Subgroup G) (R : Subgroup P) {S : Type v} [Ring S]
    (i : ℕ) (h : Subsingleton ((relChainComplex (fixedComplex (R.map P.subtype) K)
      (preFixedComplex (R.map P.subtype) L) S).homology i)) :
    Subsingleton ((relChainComplex (fixedComplex R K) (preFixedComplex R L) S).homology i) := by
  let e : MulAction.fixedPoints (R.map P.subtype) ι ≃ MulAction.fixedPoints R ι :=
    Equiv.subtypeEquivRight fun v =>
      ⟨fun hv r => hv ⟨((r : P) : G), Subgroup.mem_map_of_mem _ r.2⟩, fun hv g => by
        obtain ⟨r, hr, hg⟩ := Subgroup.mem_map.mp g.2
        have := hv ⟨r, hr⟩
        change ((r : G)) • v = v at this
        change (g : G) • v = v
        rw [← hg]
        exact this⟩
  have hmap : ∀ s : Finset (MulAction.fixedPoints (R.map P.subtype) ι),
      (s.map e.toEmbedding).map (Function.Embedding.subtype _) =
        s.map (Function.Embedding.subtype _) := fun s => by
    rw [Finset.map_map]
    rfl
  refine subsingleton_homology_of_iso (relChainComplexIsoOfEquiv S _ _ _ _ e (fun s => ?_)
    (fun s => ?_)) i h
  · rw [mem_fixedComplex_iff, mem_fixedComplex_iff, hmap]
  · rw [preFixedComplex, PreAbstractSimplicialComplex.mem_restrict_iff_map, preFixedComplex,
      PreAbstractSimplicialComplex.mem_restrict_iff_map, hmap]

variable [Fintype G] [IsRegularAction K G] [IsInvariant L G]
  [LinearOrder (MulAction.orbitRel.Quotient G ι)] [IsOrbitOrder G ι]
  (hLK : L ≤ K.toPreAbstractSimplicialComplex)

include hLK in
/-- **Theorem III.5.5, mod `p`** (Bredon, p. 132): if `H_i(K^P, L^P; 𝔽_p) = 0` for `i ≤ n` and all
`p`-subgroups `P` of the finite group `G`, then `H_i(K/G, L/G; 𝔽_p) = 0` for `i ≤ n`. -/
theorem quotient_subsingleton_homology_of_pSubgroups (p : ℕ) [Fact p.Prime] (n : ℕ)
    (hyp : ∀ R : Subgroup G, IsPGroup p R → ∀ i ≤ n, Subsingleton
      ((relChainComplex (fixedComplex R K) (preFixedComplex R L) (ZMod p)).homology i)) :
    ∀ i ≤ n, Subsingleton
      ((relChainComplex (K.quotient G) (preQuotient G L) (ZMod p)).homology i) := by
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  let _ := orbitQuotientLinearOrder (P : Subgroup G) ι
  have hP := quotient_subsingleton_homology_of_isPGroup (Nat.card P) rfl P.isPGroup K L hLK n
    fun R i hi => subsingleton_homology_fixed_map (P : Subgroup G) R i
      (hyp _ ((P.isPGroup.to_subgroup R).map (P : Subgroup G).subtype) i hi)
  have hunit : IsUnit ((P : Subgroup G).index : ZMod p) := by
    rw [isUnit_iff_ne_zero, Ne, ZMod.natCast_eq_zero_iff]
    exact P.not_dvd_index
  exact fun i hi => quotient_subsingleton_homology_of_subgroup hLK (P : Subgroup G) hunit i
    (hP i hi)

include hLK in
/-- **Theorem III.5.5, integral clause** (Bredon, p. 132): if the hypothesis of III.5.5 holds for
every prime and `H_i(K, L; ℤ) = 0` for `i ≤ n`, then `H_i(K/G, L/G; ℤ) = 0` for `i ≤ n`. -/
theorem quotient_subsingleton_homology_int_of_pSubgroups (n : ℕ)
    (hyp : ∀ p : ℕ, p.Prime → ∀ R : Subgroup G, IsPGroup p R → ∀ i ≤ n, Subsingleton
      ((relChainComplex (fixedComplex R K) (preFixedComplex R L) (ZMod p)).homology i))
    (hint : ∀ i ≤ n, Subsingleton ((relChainComplex K L ℤ).homology i)) :
    ∀ i ≤ n, Subsingleton ((relChainComplex (K.quotient G) (preQuotient G L) ℤ).homology i) :=
  fun i hi => quotient_subsingleton_homology_int hLK i
    (fun q hq => by
      have : Fact q.Prime := ⟨hq⟩
      exact quotient_subsingleton_homology_of_pSubgroups hLK q n (hyp q hq) i hi)
    (hint i hi)

end FiniteGroup

end TopComb.Smith
