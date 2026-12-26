module

public import TopComb.FiniteSpaces.FixedPoints
public import TopComb.Evasive.Nonevasive

/-!
# Minimal complexes and vertex-transitive complexes

A vertex `v` of a simplicial complex `K` is *dominated* by `w` if `σ ∪ {w}` is a face for every face
`σ` that contains `v`. Call two vertices equivalent if each of them is dominated by the other
(`TopComb.FiniteSpaces.dominanceSetoid`). A set of vertices is a face of `K` if and only if its
image in the complex `K.map Quotient.mk` of the equivalence classes is a face
(`TopComb.FiniteSpaces.image_mk_mem_map_iff`), so `K` is obtained from the complex of the classes by
replacing the vertices by simplices, and the two complexes have the same strong homotopy type
(`TopComb.FiniteSpaces.sameStrongHomotopyType_map_mk`).

Now let a group act on the finite complex `K`, transitively on the vertices.

* `TopComb.FiniteSpaces.DominatedBy.symm`: being dominated is a symmetric relation.
* `TopComb.FiniteSpaces.isIrreducible_map_mk`: the complex of the classes has no dominated vertices;
  hence it is the core of `K`. It has a vertex-transitive group action as well.
* `TopComb.FiniteSpaces.exists_ncard_fiber_eq`: all classes have the same number `n` of elements;
  hence `K` is the `n`-th multiple of its core.
* `TopComb.FiniteSpaces.isIrreducible_or_univ_mem_of_prime`: if the number of vertices is prime, `K`
  has no dominated vertices or is a simplex.
* `TopComb.FiniteSpaces.isNonevasive_map_mk`: if `K` is nonevasive, so is its core.
* `TopComb.FiniteSpaces.univ_mem_of_forall_isIrreducible`: the evasiveness conjecture for simplicial
  complexes (a vertex-transitive nonevasive complex is a simplex) follows from the case of complexes
  without dominated vertices.

The statement on nonevasive complexes holds without a group, for every complex that is obtained from
`L` by replacing vertices by simplices (`TopComb.FiniteSpaces.isNonevasive_of_image_mem_iff`).

## References

* J. A. Barmak and E. G. Minian, *Strong homotopy types, nerves and collapses*, arXiv:0907.2954,
  Section 6.
-/

@[expose] public section

open Set PreAbstractSimplicialComplex TauCeti.PreAbstractSimplicialComplex TopComb.Smith

namespace TopComb.FiniteSpaces

/-! ### Replacing vertices by simplices -/

section Replace

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] in
/-- **Replacing vertices by simplices reflects nonevasiveness** (compare arXiv:0907.2954, Theorem
6.12, on `n`-collapsible complexes). Let `p` map the vertices of `K` onto the vertices of `L`, such
that a set of vertices of `K` is a face if and only if its image is a face of `L`. If `K` is
nonevasive, so is `L`. -/
theorem isNonevasive_of_image_mem_iff {K : PreAbstractSimplicialComplex ι}
    {L : PreAbstractSimplicialComplex κ} {p : ι → κ} (hK : IsNonevasive K)
    (hmem : ∀ σ : Finset ι, (∀ x ∈ σ, ({x} : Finset ι) ∈ K) → (σ ∈ K ↔ σ.image p ∈ L))
    (hsurj : ∀ b, ({b} : Finset κ) ∈ L → ∃ x, ({x} : Finset ι) ∈ K ∧ p x = b) :
    IsNonevasive L := by
  classical
  induction hK using IsNonevasive.induction generalizing L with
  | point v =>
    have hv : ({v} : Finset ι) ∈ point v := mem_point.2 rfl
    have hvert : ∀ b, ({b} : Finset κ) ∈ L → b = p v := fun b hb => by
      obtain ⟨x, hx, rfl⟩ := hsurj b hb
      rw [Finset.singleton_injective (mem_point.1 hx)]
    have hpv : ({p v} : Finset κ) ∈ L := by
      have := (hmem {v} (by simp)).1 hv
      rwa [Finset.image_singleton] at this
    have : L = point (p v) := by
      refine SetLike.ext fun τ => ⟨fun hτ => mem_point.2 ?_, fun hτ => mem_point.1 hτ ▸ hpv⟩
      refine Finset.eq_singleton_iff_nonempty_unique_mem.2
        ⟨(L.isRelLowerSet_faces hτ).1, fun b hb => hvert b ?_⟩
      exact (L.isRelLowerSet_faces hτ).2 (Finset.singleton_subset_iff.2 hb)
        (Finset.singleton_nonempty b)
    exact this ▸ .point (p v)
  | step K v hdel hlink ih₁ ih₂ =>
    have hv : ({v} : Finset ι) ∈ K := hlink.singleton_mem
    have hdelv : ∀ x, ({x} : Finset ι) ∈ deletion K {v} ↔ ({x} : Finset ι) ∈ K ∧ x ≠ v :=
      fun x => by
        rw [mem_deletion, Finset.singleton_subset_iff, Finset.mem_singleton, eq_comm]
    by_cases hfib : ∃ x, ({x} : Finset ι) ∈ K ∧ x ≠ v ∧ p x = p v
    · -- another vertex has the same image, so the deletion of `v` has the same image
      refine ih₁ (fun σ hσ => ?_) fun b hb => ?_
      · have hσ' : ∀ x ∈ σ, ({x} : Finset ι) ∈ K := fun x hx => ((hdelv x).1 (hσ x hx)).1
        rw [← hmem σ hσ', mem_deletion, Finset.singleton_subset_iff]
        exact and_iff_left fun h => ((hdelv v).1 (hσ v h)).2 rfl
      · obtain ⟨x, hx, rfl⟩ := hsurj b hb
        by_cases hxv : x = v
        · obtain ⟨y, hy, hyv, hyp⟩ := hfib
          exact ⟨y, (hdelv y).2 ⟨hy, hyv⟩, hyp.trans (congrArg p hxv.symm)⟩
        · exact ⟨x, (hdelv x).2 ⟨hx, hxv⟩, rfl⟩
    · -- `v` is the only vertex over `p v`
      have hfib' : ∀ x, ({x} : Finset ι) ∈ K → x ≠ v → p x ≠ p v := fun x hx hxv h =>
        hfib ⟨x, hx, hxv, h⟩
      have himg : ∀ σ : Finset ι, (∀ x ∈ σ, ({x} : Finset ι) ∈ K) → (p v ∈ σ.image p ↔ v ∈ σ) :=
        fun σ hσ => by
          refine ⟨fun h => ?_, Finset.mem_image_of_mem p⟩
          obtain ⟨x, hx, hxp⟩ := Finset.mem_image.1 h
          by_contra hvσ
          exact hfib' x (hσ x hx) (fun e => hvσ (e ▸ hx)) hxp
      refine .of_deletion_link (v := p v) (ih₁ (fun σ hσ => ?_) fun b hb => ?_)
        (ih₂ (fun σ hσ => ?_) fun b hb => ?_)
      · have hσ' : ∀ x ∈ σ, ({x} : Finset ι) ∈ K := fun x hx => ((hdelv x).1 (hσ x hx)).1
        rw [mem_deletion, mem_deletion, Finset.singleton_subset_iff, Finset.singleton_subset_iff,
          himg σ hσ', hmem σ hσ']
      · obtain ⟨hbL, hbv⟩ := mem_deletion.1 hb
        obtain ⟨x, hx, rfl⟩ := hsurj b hbL
        exact ⟨x, (hdelv x).2 ⟨hx, fun e => hbv (by rw [e])⟩, rfl⟩
      · have hσ' : ∀ x ∈ σ, ({x} : Finset ι) ∈ K := fun x hx => (mem_link.1 (hσ x hx)).1
        rw [mem_link_nonempty, mem_link_nonempty, Finset.disjoint_singleton_right,
          Finset.disjoint_singleton_right, himg σ hσ', Finset.image_nonempty, hmem (σ ∪ {v}) ?_,
          Finset.image_union, Finset.image_singleton]
        intro x hx
        rcases Finset.mem_union.1 hx with hx | hx
        · exact hσ' x hx
        · exact Finset.mem_singleton.1 hx ▸ hv
      · obtain ⟨hbL, hdisj, hb'⟩ := mem_link.1 hb
        obtain ⟨x, hx, rfl⟩ := hsurj b hbL
        have hxv : x ≠ v := fun e => by simp [e] at hdisj
        refine ⟨x, mem_link.2 ⟨hx, by simpa using hxv, (hmem _ ?_).2 ?_⟩, rfl⟩
        · intro y hy
          rcases Finset.mem_union.1 hy with hy | hy
          · exact Finset.mem_singleton.1 hy ▸ hx
          · exact Finset.mem_singleton.1 hy ▸ hv
        · rwa [Finset.image_union, Finset.image_singleton, Finset.image_singleton]

end Replace

/-! ### Domination -/

section Domination

variable {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {u v w : ι}

/-- `v` is *dominated by* `w` in `K` (or equal to `w`): the set `σ ∪ {w}` is a face for every face
`σ` that contains `v`. -/
def DominatedBy (K : PreAbstractSimplicialComplex ι) (v w : ι) : Prop :=
  ∀ s ∈ K, v ∈ s → insert w s ∈ K

theorem DominatedBy.refl (K : PreAbstractSimplicialComplex ι) (v : ι) : DominatedBy K v v :=
  fun s hs hv => by rwa [Finset.insert_eq_of_mem hv]

theorem DominatedBy.trans (h : DominatedBy K u v) (h' : DominatedBy K v w) : DominatedBy K u w :=
  fun s hs hu => (K.isRelLowerSet_faces (h' _ (h s hs hu) (Finset.mem_insert_self v s))).2
    (Finset.insert_subset_insert w (Finset.subset_insert v s)) (Finset.insert_nonempty w s)

/-- Vertices that dominate vertices of a face `τ` can be added to `τ`. -/
theorem union_mem_of_forall_dominatedBy {τ σ : Finset ι} (hτ : τ ∈ K)
    (h : ∀ x ∈ σ, ∃ y ∈ τ, DominatedBy K y x) : σ ∪ τ ∈ K := by
  induction σ using Finset.induction_on with
  | empty => simpa using hτ
  | insert a σ _ ih =>
    obtain ⟨y, hy, hya⟩ := h a (Finset.mem_insert_self a σ)
    rw [Finset.insert_union]
    exact hya _ (ih fun x hx => h x (Finset.mem_insert_of_mem hx)) (Finset.mem_union_right σ hy)

/-- Two vertices are equivalent if each of them is dominated by the other. -/
def dominanceSetoid (K : PreAbstractSimplicialComplex ι) : Setoid ι where
  r v w := DominatedBy K v w ∧ DominatedBy K w v
  iseqv :=
    { refl := fun v => ⟨.refl K v, .refl K v⟩
      symm := And.symm
      trans := fun h h' => ⟨h.1.trans h'.1, h'.2.trans h.2⟩ }

theorem mk_eq_mk_iff : Quotient.mk (dominanceSetoid K) v = Quotient.mk (dominanceSetoid K) w ↔
    DominatedBy K v w ∧ DominatedBy K w v := Quotient.eq

variable [DecidableEq (Quotient (dominanceSetoid K))]

/-- **A set is a face of `K` if and only if its set of classes is a face of the complex of the
classes.** -/
theorem image_mk_mem_map_iff {σ : Finset ι} :
    σ.image (Quotient.mk (dominanceSetoid K)) ∈ K.map (Quotient.mk (dominanceSetoid K)) ↔
      σ ∈ K := by
  refine ⟨fun h => ?_, fun h => mem_map_iff.2 ⟨σ, h, rfl⟩⟩
  obtain ⟨τ, hτ, e⟩ := mem_map_iff.1 h
  have hne : σ.Nonempty := by
    rw [← Finset.image_nonempty (f := Quotient.mk (dominanceSetoid K)), ← e, Finset.image_nonempty]
    exact (K.isRelLowerSet_faces hτ).1
  refine (K.isRelLowerSet_faces (union_mem_of_forall_dominatedBy hτ fun x hx => ?_)).2
    Finset.subset_union_left hne
  obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 (e ▸ Finset.mem_image_of_mem _ hx)
  exact ⟨y, hy, (mk_eq_mk_iff.1 hyx).1⟩

/-- **`K` and the complex of its classes have the same strong homotopy type.** -/
theorem sameStrongHomotopyType_map_mk :
    SameStrongHomotopyType K (K.map (Quotient.mk (dominanceSetoid K))) := by
  have hout : ∀ τ : Finset (Quotient (dominanceSetoid K)),
      (τ.image Quotient.out).image (Quotient.mk (dominanceSetoid K)) = τ := fun τ => by
    rw [Finset.image_image]
    exact (Finset.image_congr fun q _ => Quotient.out_eq q).trans Finset.image_id
  let f : SimplicialMap K (K.map (Quotient.mk (dominanceSetoid K))) :=
    ⟨Quotient.mk (dominanceSetoid K), fun σ hσ => mem_map_iff.2 ⟨σ, hσ, rfl⟩⟩
  let g : SimplicialMap (K.map (Quotient.mk (dominanceSetoid K))) K :=
    ⟨Quotient.out, fun τ hτ => image_mk_mem_map_iff.1 (by rwa [hout])⟩
  refine ⟨f, g, .of_areContiguous fun σ hσ => ?_, .of_eqOn fun q _ => ?_⟩
  · refine image_mk_mem_map_iff.1 ?_
    rw [SimplicialMap.coe_comp, Finset.image_union, SimplicialMap.coe_id, Finset.image_id,
      Finset.image_comp]
    change ((σ.image (Quotient.mk (dominanceSetoid K))).image Quotient.out).image _ ∪ _ ∈ _
    rw [hout, Finset.union_idempotent]
    exact image_mk_mem_map_iff.2 hσ
  · rw [SimplicialMap.comp_apply, SimplicialMap.id_apply]
    exact Quotient.out_eq q

/-- **If `K` is nonevasive, so is the complex of its classes.** For vertex-transitive complexes,
this complex is the core (arXiv:0907.2954, Corollary 6.13). -/
theorem isNonevasive_map_mk (hK : IsNonevasive K) :
    IsNonevasive (K.map (Quotient.mk (dominanceSetoid K))) := by
  refine isNonevasive_of_image_mem_iff hK (fun σ _ => image_mk_mem_map_iff.symm) fun q hq => ?_
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  exact ⟨x, image_mk_mem_map_iff.1 (by rwa [Finset.image_singleton]), rfl⟩

end Domination

/-! ### Vertex-transitive complexes -/

section Transitive

variable {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι} {G : Type*} [Group G]
  [MulAction G ι] [IsInvariant K G] {v w : ι}

theorem DominatedBy.smul (h : DominatedBy K v w) (g : G) : DominatedBy K (g • v) (g • w) := by
  intro s hs hv
  have h1 := h _ (IsInvariant.smul_mem g⁻¹ hs) (Finset.mem_map.2 ⟨g • v, hv, inv_smul_smul g v⟩)
  have h2 := IsInvariant.smul_mem (L := K) g h1
  convert h2 using 1
  ext x
  simp [Finset.mem_map]

/-- **In a vertex-transitive finite complex the dominated vertices dominate**
(arXiv:0907.2954, Proposition 6.6). -/
theorem DominatedBy.symm [Finite ι] (G : Type*) [Group G] [MulAction G ι] [IsInvariant K G]
    [MulAction.IsPretransitive G ι] (h : DominatedBy K v w) : DominatedBy K w v := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G v w
  have key : ∀ n : ℕ, DominatedBy K (g • v) (g ^ (n + 1) • v) := fun n => by
    induction n with
    | zero => simpa using DominatedBy.refl K (g • v)
    | succ n ih =>
      refine ih.trans ?_
      have := h.smul (g ^ (n + 1))
      rwa [smul_smul, ← pow_succ] at this
  obtain ⟨n, hn, hgn⟩ :=
    (isOfFinOrder_of_finite (MulAction.toPerm g : Equiv.Perm ι)).exists_pow_eq_one
  have hv : g ^ n • v = v := by
    have := DFunLike.congr_fun hgn v
    rwa [← MulAction.toPermHom_apply, ← map_pow] at this
  have := key (n - 1)
  rwa [Nat.sub_add_cancel hn, hv] at this

/-- The action of `G` on the classes. -/
instance dominanceMulAction : MulAction G (Quotient (dominanceSetoid K)) where
  smul g := Quotient.map (g • ·) fun _ _ h => ⟨h.1.smul g, h.2.smul g⟩
  one_smul q := Quotient.inductionOn q fun v => congrArg (Quotient.mk _) (one_smul G v)
  mul_smul g g' q := Quotient.inductionOn q fun v => congrArg (Quotient.mk _) (mul_smul g g' v)

theorem smul_mk (g : G) (v : ι) :
    g • Quotient.mk (dominanceSetoid K) v = Quotient.mk (dominanceSetoid K) (g • v) := rfl

/-- The group acts transitively on the classes. -/
instance isPretransitive_dominance [MulAction.IsPretransitive G ι] :
    MulAction.IsPretransitive G (Quotient (dominanceSetoid K)) where
  exists_smul_eq := Quotient.ind₂ fun v w => by
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G v w
    exact ⟨g, rfl⟩

/-- **All classes have the same number of elements** (arXiv:0907.2954, Proposition 6.6). With
`image_mk_mem_map_iff` this says that `K` is a multiple of the complex of its classes
(arXiv:0907.2954, Proposition 6.9). -/
theorem exists_ncard_fiber_eq (K : PreAbstractSimplicialComplex ι) (G : Type*) [Group G]
    [MulAction G ι] [IsInvariant K G] [MulAction.IsPretransitive G ι] :
    ∃ n, ∀ q, (Quotient.mk (dominanceSetoid K) ⁻¹' {q}).ncard = n := by
  rcases isEmpty_or_nonempty (Quotient (dominanceSetoid K)) with h | ⟨⟨q₀⟩⟩
  · exact ⟨0, fun q => h.elim q⟩
  refine ⟨(Quotient.mk (dominanceSetoid K) ⁻¹' {q₀}).ncard, fun q => ?_⟩
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G q₀ q
  have : Quotient.mk (dominanceSetoid K) ⁻¹' {g • q₀} =
      (g • ·) '' (Quotient.mk (dominanceSetoid K) ⁻¹' {q₀}) := by
    ext x
    constructor
    · intro hx
      refine ⟨g⁻¹ • x, ?_, smul_inv_smul g x⟩
      rw [mem_preimage, mem_singleton_iff, ← smul_mk, mem_singleton_iff.1 hx, inv_smul_smul]
    · rintro ⟨y, hy, rfl⟩
      rw [mem_preimage, mem_singleton_iff, ← smul_mk, mem_singleton_iff.1 hy]
  rw [this, ncard_image_of_injective _ (MulAction.injective g)]

variable [DecidableEq (Quotient (dominanceSetoid K))]

/-- The complex of the classes is invariant. -/
instance isInvariant_map_mk : IsInvariant (K.map (Quotient.mk (dominanceSetoid K))) G where
  smul_mem g τ hτ := by
    obtain ⟨σ, hσ, rfl⟩ := mem_map_iff.1 hτ
    refine mem_map_iff.2 ⟨_, IsInvariant.smul_mem (L := K) g hσ, ?_⟩
    ext q
    simp only [Finset.mem_image, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩

/-- **The complex of the classes of a vertex-transitive finite complex has no dominated vertices**
(arXiv:0907.2954, Theorem 6.8). With `sameStrongHomotopyType_map_mk` this says that it is the core
of `K`. -/
theorem isIrreducible_map_mk [Finite ι] (G : Type*) [Group G] [MulAction G ι] [IsInvariant K G]
    [MulAction.IsPretransitive G ι] :
    FacetNerve.IsIrreducible (K.map (Quotient.mk (dominanceSetoid K))) := by
  rintro L ⟨q, q', -, hne, hdom, -⟩
  obtain ⟨v, rfl⟩ := Quotient.exists_rep q
  obtain ⟨w, rfl⟩ := Quotient.exists_rep q'
  have h : DominatedBy K v w := fun s hs hv => by
    rw [← image_mk_mem_map_iff, Finset.image_insert]
    convert hdom _ (image_mk_mem_map_iff.2 hs) (Finset.mem_image_of_mem _ hv)
  exact hne (mk_eq_mk_iff.2 ⟨h.symm G, h⟩)

omit [DecidableEq (Quotient (dominanceSetoid K))] in
/-- **Vertex-transitive complexes with a prime number of vertices** have no dominated vertices or
are simplices (arXiv:0907.2954, Corollary 6.10). -/
theorem isIrreducible_or_univ_mem_of_prime [Fintype ι] (hp : (Fintype.card ι).Prime)
    (K : PreAbstractSimplicialComplex ι) (G : Type*) [Group G] [MulAction G ι] [IsInvariant K G]
    [MulAction.IsPretransitive G ι] : FacetNerve.IsIrreducible K ∨ Finset.univ ∈ K := by
  classical
  obtain ⟨n, hn⟩ := exists_ncard_fiber_eq K G
  have hcard : Fintype.card ι = Fintype.card (Quotient (dominanceSetoid K)) * n := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
      (f := Quotient.mk (dominanceSetoid K)) (t := Finset.univ) fun _ _ => Finset.mem_coe.2
        (Finset.mem_univ _), Finset.sum_congr rfl fun q _ => ?_, Finset.sum_const, smul_eq_mul,
      Finset.card_univ]
    rw [← hn q, ← ncard_coe_finset]
    congr 1
    ext x
    simp
  rcases Nat.prime_mul_iff.1 (hcard ▸ hp) with ⟨-, rfl⟩ | ⟨-, h1⟩
  · -- the classes are points
    refine Or.inl ?_
    rintro L ⟨v, w, -, hne, hdom, -⟩
    have h : DominatedBy K v w := fun s hs hv => by convert hdom s hs hv
    obtain ⟨a, ha⟩ := ncard_eq_one.1 (hn (Quotient.mk _ v))
    have hv : v ∈ ({a} : Set ι) := ha ▸ rfl
    have hw : w ∈ ({a} : Set ι) := ha ▸ mk_eq_mk_iff.2 ⟨h.symm G, h⟩
    exact hne (hw.trans hv.symm)
  · -- there is only one class
    by_cases hK : ∃ σ, σ ∈ K
    · obtain ⟨σ, hσ⟩ := hK
      obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hσ).1
      have := Fintype.card_le_one_iff_subsingleton.1 h1.le
      have h := union_mem_of_forall_dominatedBy (σ := Finset.univ) hσ fun x _ =>
        ⟨v, hv, (mk_eq_mk_iff.1 (Subsingleton.elim (Quotient.mk (dominanceSetoid K) v)
          (Quotient.mk _ x))).1⟩
      rw [Finset.union_eq_left.2 (Finset.subset_univ σ)] at h
      exact Or.inr h
    · refine Or.inl ?_
      rintro L ⟨v, -, hv, -⟩
      exact hK ⟨_, mem_vertices.1 hv⟩

end Transitive

/-- **The evasiveness conjecture for simplicial complexes follows from the case of complexes without
dominated vertices** (arXiv:0907.2954, Section 6). If every vertex-transitive nonevasive complex
without dominated vertices is a point, then every vertex-transitive nonevasive complex is a simplex.
-/
theorem univ_mem_of_forall_isIrreducible.{u, v}
    (H : ∀ (κ : Type u) [Finite κ] (G : Type v) [Group G] [MulAction G κ]
      [MulAction.IsPretransitive G κ] (L : PreAbstractSimplicialComplex κ) [IsInvariant L G],
      IsNonevasive L → FacetNerve.IsIrreducible L → Nat.card κ = 1)
    {ι : Type u} [Fintype ι] {G : Type v} [Group G] [MulAction G ι] [MulAction.IsPretransitive G ι]
    {K : PreAbstractSimplicialComplex ι} [IsInvariant K G] (hK : IsNonevasive K) :
    Finset.univ ∈ K := by
  classical
  have := (Nat.card_eq_one_iff_unique.1 (H (Quotient (dominanceSetoid K)) G
    (K.map (Quotient.mk (dominanceSetoid K))) (isNonevasive_map_mk hK) (isIrreducible_map_mk G))).1
  obtain ⟨σ, hσ⟩ : ∃ σ, σ ∈ K := by
    by_contra h
    exact hK.ne_bot (eq_bot_iff.2 fun σ hσ => (h ⟨σ, hσ⟩).elim)
  obtain ⟨v, hv⟩ := (K.isRelLowerSet_faces hσ).1
  have h := union_mem_of_forall_dominatedBy (σ := Finset.univ) hσ fun x _ =>
    ⟨v, hv, (mk_eq_mk_iff.1 (Subsingleton.elim (Quotient.mk (dominanceSetoid K) v)
      (Quotient.mk _ x))).1⟩
  rwa [Finset.union_eq_left.2 (Finset.subset_univ σ)] at h

end TopComb.FiniteSpaces
