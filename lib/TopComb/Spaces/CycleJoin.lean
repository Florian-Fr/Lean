module

public import TopComb.Prime.Cyclic
public import TopComb.Prime.DomainJoin
public import TopComb.Volovikov.Ozaydin
public import TopComb.Connectivity.Join
public import TopComb.Connectivity.Polyhedron

@[expose] public section

/-!
# The joins `C_{2r}^{*k}` of cycles inside `[r]^{*2k}`

The cycle `C_{2r}` on the vertices `(i, 0), (i, 1)` of `[r]^{*2} = [r] * [r]`, with the edges
`(i, 0)–(i, 1)–(i + 1, 0)`, is invariant under the diagonal shift `i ↦ i + 1` of `ℤ/r`, which
rotates it by two vertices. Its `k`-fold join `C_{2r}^{*k}` is a subcomplex of `[r]^{*2k}`
(arXiv:1702.05466, after Theorem 4.4; arXiv:2612.02152, §9.1).

The vertex `⟨v, i⟩` of `joinCx r n = [r]^{*(n+1)}` is the label `i` in the join coordinate `v`;
the coordinates `2b, 2b + 1` form the `b`-th copy of `[r]^{*2}`.

* `cycPre r n`: the precomplex of `C_{2r}^{*k}` (`n + 1 = 2k`), the flag complex of the pairs
  `PairOK`: at most one label per coordinate, and labels `x` at `2b` and `y` at `2b + 1` with
  `x = y` or `x = y + 1`;
* `isConnBelow_poly_cycPre`: its polyhedron in `|[r]^{*(n+1)}|` is `(2m+1)`-connected below
  (`IsConnBelow`, that is, `2m`-connected) for `n = 2m + 1`, by induction with the connectivity of
  joins (`isConnBelow_poly_join`); the base case is the connected graph `C_{2r}`;
* `CycleJoin r n`: the corresponding subset of the deleted join model `J r n`, with
  `joinToJ_mem_CycleJoin`, its invariance under `ℤ/r` (`tupAct_mem_CycleJoin`), and
  `exists_mem_J_not_mem_CycleJoin`: it is a proper subset for `r ≥ 3`;
* the action of `ℤ/r = ⟨finRotate r⟩` on the polyhedron (`cycSpaceMulAction`).
-/

noncomputable section

open Finset TopologicalSpace AbstractSimplicialComplex

namespace TopComb

variable {r : ℕ}

/-! ### The precomplex -/

/-- Two vertices of `[r]^{*N}` that may lie in a common face of `C_{2r}^{*k}`: different
coordinates unless equal, and labels `x` at an even coordinate `2b` and `y` at `2b + 1` satisfy
`x = y` or `x = y + 1`. -/
def PairOK {N : ℕ} (a b : Σ _ : Fin N, Fin r) : Prop :=
  (a.1 = b.1 → a = b) ∧
    ((b.1 : ℕ) = a.1 + 1 → (a.1 : ℕ) % 2 = 0 → a.2 = b.2 ∨ a.2 = finRotate r b.2)

/-- The precomplex of `C_{2r}^{*k}` in `[r]^{*(n+1)}`, `n + 1 = 2k`: nonempty sets of vertices
any two of which are `PairOK`. -/
def cycPre (r n : ℕ) : PreAbstractSimplicialComplex (Σ _ : Fin (n + 1), Fin r) where
  faces := {σ | σ.Nonempty ∧ ∀ a ∈ σ, ∀ b ∈ σ, PairOK a b}
  isRelLowerSet_faces := by
    rintro σ ⟨hne, hσ⟩
    exact ⟨hne, fun τ hτ hτne => ⟨hτne, fun a ha b hb => hσ a (hτ ha) b (hτ hb)⟩⟩

theorem mem_cycPre {n : ℕ} {σ : Finset (Σ _ : Fin (n + 1), Fin r)} :
    σ ∈ cycPre r n ↔ σ.Nonempty ∧ ∀ a ∈ σ, ∀ b ∈ σ, PairOK a b :=
  Iff.rfl

theorem cycPre_le (n : ℕ) : cycPre r n ≤ (joinCx r n).toPreAbstractSimplicialComplex := by
  rintro σ ⟨hne, hσ⟩
  exact (TauCeti.mem_indexedJoin_iff).2 ⟨hne, fun a ha b hb h => (hσ a ha b hb).1 h⟩

/-! ### Connectivity -/

theorem finRotate_mk_of_lt {k : ℕ} (hk : k + 1 < r) :
    finRotate r ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  exact finRotate_of_lt (by omega)

/-- The two copies: the first copy of `[r]^{*2}` and `[r]^{*(n+1)}`, placed in the coordinates
`0, 1` and `2, …, n + 2` of `[r]^{*(n+3)}`. -/
def cycEmb (r n : ℕ) :
    (Σ _ : Fin 2, Fin r) ⊕ (Σ _ : Fin (n + 1), Fin r) ↪ Σ _ : Fin (n + 3), Fin r where
  toFun := Sum.elim (fun a => ⟨⟨a.1, by omega⟩, a.2⟩) (fun a => ⟨⟨a.1 + 2, by omega⟩, a.2⟩)
  inj' := by
    rintro (⟨v, i⟩ | ⟨v, i⟩) (⟨w, j⟩ | ⟨w, j⟩) h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Sigma.mk.injEq, Fin.mk.injEq] at h
    · obtain ⟨h1, h2⟩ := h
      have : v = w := Fin.ext h1
      subst this
      simp_all
    · omega
    · omega
    · obtain ⟨h1, h2⟩ := h
      have : v = w := Fin.ext (by omega)
      subst this
      simp_all

theorem pairOK_cycEmb_inl {n : ℕ} (a b : Σ _ : Fin 2, Fin r) :
    PairOK (cycEmb r n (.inl a)) (cycEmb r n (.inl b)) ↔ PairOK a b := by
  obtain ⟨v, i⟩ := a
  obtain ⟨w, j⟩ := b
  simp only [PairOK, cycEmb, Function.Embedding.coeFn_mk, Sum.elim_inl, Sigma.mk.injEq,
    Fin.ext_iff]

theorem pairOK_cycEmb_inr {n : ℕ} (a b : Σ _ : Fin (n + 1), Fin r) :
    PairOK (cycEmb r n (.inr a)) (cycEmb r n (.inr b)) ↔ PairOK a b := by
  obtain ⟨v, i⟩ := a
  obtain ⟨w, j⟩ := b
  simp only [PairOK, cycEmb, Function.Embedding.coeFn_mk, Sum.elim_inr, Sigma.mk.injEq,
    Fin.ext_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => ?_, fun h h' => h2 (by omega) (by omega)⟩
    obtain ⟨e1, e2⟩ := h1 (by omega)
    exact ⟨by omega, e2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => ?_, fun h h' => h2 (by omega) (by omega)⟩
    obtain ⟨e1, e2⟩ := h1 (by omega)
    exact ⟨by omega, e2⟩

theorem pairOK_cycEmb_inl_inr {n : ℕ} (a : Σ _ : Fin 2, Fin r) (b : Σ _ : Fin (n + 1), Fin r) :
    PairOK (cycEmb r n (.inl a)) (cycEmb r n (.inr b)) ∧
      PairOK (cycEmb r n (.inr b)) (cycEmb r n (.inl a)) := by
  obtain ⟨v, i⟩ := a
  obtain ⟨w, j⟩ := b
  simp only [PairOK, cycEmb, Function.Embedding.coeFn_mk, Sum.elim_inl, Sum.elim_inr,
    Sigma.mk.injEq, Fin.mk.injEq]
  have hv := v.isLt
  refine ⟨⟨fun h => by omega, fun h h' => by omega⟩, ⟨fun h => by omega, fun h h' => by omega⟩⟩

theorem cycEmb_surjective (n : ℕ) : Function.Surjective (cycEmb r n) := by
  rintro ⟨⟨v, hv⟩, i⟩
  by_cases h : v < 2
  · exact ⟨.inl ⟨⟨v, h⟩, i⟩, rfl⟩
  · refine ⟨.inr ⟨⟨v - 2, by omega⟩, i⟩, ?_⟩
    simp only [cycEmb, Function.Embedding.coeFn_mk, Sum.elim_inr, Sigma.mk.injEq]
    exact ⟨Fin.ext (by simp; omega), HEq.rfl⟩

/-- `C_{2r}^{*(k+1)} = C_{2r} * C_{2r}^{*k}`, after relabeling the vertices. -/
theorem cycPre_join_map (n : ℕ) :
    ((cycPre r 1).join (cycPre r n)).map (cycEmb r n) = cycPre r (n + 2) := by
  classical
  refine SetLike.ext fun τ => ?_
  rw [PreAbstractSimplicialComplex.mem_map_iff]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    obtain ⟨hne, hl, hr⟩ := PreAbstractSimplicialComplex.mem_join_iff.1 hσ
    refine ⟨hne.image _, ?_⟩
    simp only [mem_image]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rcases x with x | x <;> rcases y with y | y
    · rcases hl with hl | hl
      · exact absurd (mem_toLeft.2 hx) (by rw [hl]; exact notMem_empty _)
      · exact (pairOK_cycEmb_inl x y).2 (hl.2 x (mem_toLeft.2 hx) y (mem_toLeft.2 hy))
    · exact (pairOK_cycEmb_inl_inr x y).1
    · exact (pairOK_cycEmb_inl_inr y x).2
    · rcases hr with hr | hr
      · exact absurd (mem_toRight.2 hx) (by rw [hr]; exact notMem_empty _)
      · exact (pairOK_cycEmb_inr x y).2 (hr.2 x (mem_toRight.2 hx) y (mem_toRight.2 hy))
  · rintro ⟨hne, hτ⟩
    refine ⟨τ.preimage (cycEmb r n) (cycEmb r n).injective.injOn,
      PreAbstractSimplicialComplex.mem_join_iff.2 ⟨?_, ?_, ?_⟩, ?_⟩
    · obtain ⟨a, ha⟩ := hne
      obtain ⟨x, rfl⟩ := cycEmb_surjective n a
      exact ⟨x, by simpa using ha⟩
    · by_cases h : (τ.preimage (cycEmb r n) (cycEmb r n).injective.injOn).toLeft = ∅
      · exact Or.inl h
      · refine Or.inr ⟨nonempty_iff_ne_empty.2 h, fun x hx y hy => ?_⟩
        simp only [mem_toLeft, mem_preimage] at hx hy
        exact (pairOK_cycEmb_inl x y).1 (hτ _ hx _ hy)
    · by_cases h : (τ.preimage (cycEmb r n) (cycEmb r n).injective.injOn).toRight = ∅
      · exact Or.inl h
      · refine Or.inr ⟨nonempty_iff_ne_empty.2 h, fun x hx y hy => ?_⟩
        simp only [mem_toRight, mem_preimage] at hx hy
        exact (pairOK_cycEmb_inr x y).1 (hτ _ hx _ hy)
    · exact image_preimage_of_bijective τ
        ⟨(cycEmb r n).injective, cycEmb_surjective n⟩

/-- The base case: the cycle `C_{2r}` is connected. -/
theorem isConnBelow_poly_cycPre_one (hr : 1 ≤ r) :
    IsConnBelow 1 (poly (joinCx r 1) (cycPre r 1)) := by
  classical
  rw [← IsConnBelow.homeomorph_iff (PreCx.polyHomeomorph (joinCx r 1) (cycPre_le 1))]
  have hs : ∀ a, ({a} : Finset (Σ _ : Fin 2, Fin r)) ∈ cycPre r 1 := fun a =>
    ⟨singleton_nonempty a, fun x hx y hy => by
      rw [mem_singleton] at hx hy
      subst hx hy
      exact ⟨fun _ => rfl, fun h => by omega⟩⟩
  have : Nonempty {a : Σ _ : Fin 2, Fin r // ({a} : Finset _) ∈ cycPre r 1} :=
    ⟨⟨⟨0, ⟨0, hr⟩⟩, hs _⟩⟩
  refine isConnBelow_one_of_connected_graph _ ?_
  -- Every vertex is joined to `⟨0, 0⟩` by edges `(i, 0)–(i, 1)–(i + 1, 0)`.
  let V := (PreCx.toCx (cycPre r 1))
  let mk : (Σ _ : Fin 2, Fin r) → {a : Σ _ : Fin 2, Fin r // ({a} : Finset _) ∈ cycPre r 1} :=
    fun a => ⟨a, hs a⟩
  have hedge : ∀ a b, PairOK a b → PairOK b a →
      VertexComponents.ofVertex V (mk a) = VertexComponents.ofVertex V (mk b) := by
    intro a b hab hba
    apply Quot.sound
    change ({mk a, mk b} : Finset _).map _ ∈ cycPre r 1
    refine ⟨by simp, ?_⟩
    simp only [map_insert, map_singleton, Function.Embedding.coe_subtype, mem_insert,
      mem_singleton]
    rintro x hx y hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hs _).2 _ (mem_singleton_self _) _ (mem_singleton_self _)
    · exact hab
    · exact hba
    · exact (hs _).2 _ (mem_singleton_self _) _ (mem_singleton_self _)
  have h01 : ∀ i : Fin r, VertexComponents.ofVertex V (mk ⟨0, i⟩) =
      VertexComponents.ofVertex V (mk ⟨1, i⟩) := fun i =>
    hedge _ _ ⟨fun h => by simp at h, fun _ _ => Or.inl rfl⟩ ⟨fun h => by simp at h,
      fun h => by simp at h⟩
  have h10 : ∀ i : Fin r, VertexComponents.ofVertex V (mk ⟨1, i⟩) =
      VertexComponents.ofVertex V (mk ⟨0, finRotate r i⟩) := fun i =>
    hedge _ _ ⟨fun h => by simp at h, fun h => by simp at h⟩
      ⟨fun h => by simp at h, fun _ _ => Or.inr rfl⟩
  have hk : ∀ k (hk : k < r), VertexComponents.ofVertex V (mk ⟨0, ⟨k, hk⟩⟩) =
      VertexComponents.ofVertex V (mk ⟨0, ⟨0, hr⟩⟩) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      calc VertexComponents.ofVertex V (mk ⟨0, ⟨k + 1, hk⟩⟩)
          = VertexComponents.ofVertex V (mk ⟨0, finRotate r ⟨k, by omega⟩⟩) := by
            rw [finRotate_mk_of_lt hk]
        _ = VertexComponents.ofVertex V (mk ⟨0, ⟨k, by omega⟩⟩) := by
            rw [← h10, ← h01]
        _ = _ := ih (by omega)
  have hall : ∀ a, VertexComponents.ofVertex V (mk a) =
      VertexComponents.ofVertex V (mk ⟨0, ⟨0, hr⟩⟩) := by
    rintro ⟨⟨v, hv⟩, i⟩
    obtain rfl | rfl : v = 0 ∨ v = 1 := by omega
    · exact hk i.1 i.2
    · rw [← hk i.1 i.2]
      exact (h01 i).symm
  rintro ⟨v, hv⟩ ⟨w, hw⟩
  exact (hall v).trans (hall w).symm

/-- **`C_{2r}^{*(m+1)}` is `2m`-connected** (it is homeomorphic to `S^{2m+1}`): its polyhedron
in `|[r]^{*(2m+2)}|` is `IsConnBelow (2m + 1)`. -/
theorem isConnBelow_poly_cycPre (hr : 1 ≤ r) (m : ℕ) :
    IsConnBelow (2 * m + 1) (poly (joinCx r (2 * m + 1)) (cycPre r (2 * m + 1))) := by
  classical
  induction m with
  | zero => exact isConnBelow_poly_cycPre_one hr
  | succ m ih =>
    have h := isConnBelow_poly_join (joinCx r 1) (joinCx r (2 * m + 1)) (cycPre_le 1)
      (cycPre_le (2 * m + 1)) (isConnBelow_poly_cycPre_one hr) ih
    have hle : ((cycPre r 1).join (cycPre r (2 * m + 1))).map (cycEmb r (2 * m + 1)) ≤
        (joinCx r (2 * m + 1 + 2)).toPreAbstractSimplicialComplex := by
      rw [cycPre_join_map]
      exact cycPre_le _
    have h' := (isConnBelow_poly_relabel (K := (joinCx r 1).join (joinCx r (2 * m + 1)))
      (L := joinCx r (2 * m + 1 + 2)) _ (cycEmb r (2 * m + 1))
      (by
        rw [AbstractSimplicialComplex.join_toPreAbstractSimplicialComplex]
        exact PreAbstractSimplicialComplex.join_mono (cycPre_le 1) (cycPre_le _)) hle).1 h
    rw [cycPre_join_map, show 1 + (2 * m + 1) + 1 = 2 * (m + 1) + 1 by ring] at h'
    exact h'

/-! ### The subset of the deleted join -/

/-- `C_{2r}^{*k}` in the deleted join model `J r n` (`n + 1 = 2k`): the points whose support is a
face of `cycPre r n`. -/
def CycleJoin (r n : ℕ) : Set (Fin r → Fin (n + 1) → ℝ) :=
  {z | z ∈ J r n ∧ ∀ (i j : Fin r) (v w : Fin (n + 1)), z i v ≠ 0 → z j w ≠ 0 →
    (w : ℕ) = v + 1 → (v : ℕ) % 2 = 0 → i = j ∨ i = finRotate r j}

theorem CycleJoin_subset_J (n : ℕ) : CycleJoin r n ⊆ J r n := fun _ hz => hz.1

/-- The points of the polyhedron of `cycPre r n` map into `CycleJoin r n`. -/
theorem joinToJ_mem_CycleJoin {n : ℕ} {x : (joinCx r n).Realization}
    (hx : x ∈ poly (joinCx r n) (cycPre r n)) : joinToJ x ∈ CycleJoin r n := by
  refine ⟨joinToJ_mem_J x, fun i j v w hi hj hw hv => ?_⟩
  rw [joinToJ_apply] at hi hj
  have := (hx.2 ⟨v, i⟩ (Finsupp.mem_support_iff.2 hi) ⟨w, j⟩ (Finsupp.mem_support_iff.2 hj)).2
    hw hv
  exact this

/-- The elements of the cyclic group `⟨finRotate r⟩` commute with `finRotate r`. -/
theorem commute_finRotate_of_mem_zpowers {h : Equiv.Perm (Fin r)}
    (hh : h ∈ Subgroup.zpowers (finRotate r)) : h * finRotate r = finRotate r * h := by
  obtain ⟨k, rfl⟩ := hh
  exact (Commute.zpow_self (finRotate r) k).eq

/-- `CycleJoin r n` is invariant under `ℤ/r = ⟨finRotate r⟩`. -/
theorem tupAct_mem_CycleJoin {n : ℕ} {h : Equiv.Perm (Fin r)}
    (hh : h ∈ Subgroup.zpowers (finRotate r)) {z : Fin r → Fin (n + 1) → ℝ}
    (hz : z ∈ CycleJoin r n) : tupAct h z ∈ CycleJoin r n := by
  refine ⟨tupAct_mem_J h hz.1, fun i j v w hi hj hw hv => ?_⟩
  rw [tupAct_apply] at hi hj
  rcases hz.2 _ _ v w hi hj hw hv with h1 | h1
  · exact Or.inl (h.symm.injective h1)
  · right
    have hc := congrArg (fun π : Equiv.Perm (Fin r) => π (h.symm j))
      (commute_finRotate_of_mem_zpowers hh)
    simp only [Equiv.Perm.mul_apply, Equiv.apply_symm_apply] at hc
    rw [← hc, ← h1, Equiv.apply_symm_apply]

/-- For `r ≥ 3` and `n ≥ 1`, `C_{2r}^{*k}` is a proper subset of `[r]^{*(n+1)}`: the point
halfway between the label `0` in coordinate `0` and the label `1` in coordinate `1`. -/
theorem exists_mem_J_not_mem_CycleJoin (hr : 3 ≤ r) {n : ℕ} (hn : 1 ≤ n) :
    ∃ z ∈ J r n, z ∉ CycleJoin r n := by
  classical
  let i0 : Fin r := ⟨0, by omega⟩
  let i1 : Fin r := ⟨1, by omega⟩
  let v0 : Fin (n + 1) := ⟨0, by omega⟩
  let v1 : Fin (n + 1) := ⟨1, by omega⟩
  let z : Fin r → Fin (n + 1) → ℝ := fun i v =>
    (if i = i0 then (if v = v0 then 1 / 2 else 0) else 0) +
      (if i = i1 then (if v = v1 then 1 / 2 else 0) else 0)
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hv01 : v0 ≠ v1 := by simp [v0, v1, Fin.ext_iff]
  refine ⟨z, ⟨fun i v => ?_, ?_, fun i j hij => ?_⟩, fun hz => ?_⟩
  · simp only [z]; split_ifs <;> norm_num
  · simp only [z, Finset.sum_add_distrib, Finset.sum_ite_irrel, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_const_zero]
    norm_num
  · rw [disjoint_supp_iff]
    have hv10 : v1 ≠ v0 := hv01.symm
    intro v
    simp only [z]
    by_cases hi0 : i = i0 <;> by_cases hi1 : i = i1 <;> by_cases hj0 : j = i0 <;>
      by_cases hj1 : j = i1 <;> simp_all
  · have hz0 : z i0 v0 ≠ 0 := by simp [z, h01]
    have hz1 : z i1 v1 ≠ 0 := by simp [z, h01.symm]
    rcases hz.2 i0 i1 v0 v1 hz0 hz1 rfl rfl with h | h
    · exact h01 h
    · rw [show i1 = ⟨1, by omega⟩ from rfl, finRotate_mk_of_lt (by omega)] at h
      simp [i0, Fin.ext_iff] at h

/-! ### The action of `ℤ/r` on the polyhedron -/

/-- The polyhedron of `cycPre r n`, a subspace of `|[r]^{*(n+1)}|`. -/
abbrev CycSpace (r n : ℕ) : Type := poly (joinCx r n) (cycPre r n)

theorem smul_mem_cycSpace {n : ℕ} (g : Subgroup.zpowers (finRotate r))
    {x : (joinCx r n).Realization} (hx : x ∈ poly (joinCx r n) (cycPre r n)) :
    (letI := (joinCx r n).realizationMulAction (Subgroup.zpowers (finRotate r)); g • x) ∈
      poly (joinCx r n) (cycPre r n) := by
  classical
  let _ := (joinCx r n).realizationMulAction (Subgroup.zpowers (finRotate r))
  rw [mem_poly, AbstractSimplicialComplex.realizationMulAction_smul_val,
    Finsupp.mapDomain_support_of_injective (MulAction.injective g)]
  obtain ⟨hne, hσ⟩ := hx
  refine ⟨hne.image _, ?_⟩
  simp only [mem_image]
  rintro _ ⟨⟨v, i⟩, ha, rfl⟩ _ ⟨⟨w, j⟩, hb, rfl⟩
  obtain ⟨h1, h2⟩ := hσ _ ha _ hb
  have hg : ∀ k : Fin r, g • k = (g : Equiv.Perm (Fin r)) k := fun _ => rfl
  simp only [Sigma.smul_mk, PairOK, Sigma.mk.injEq, hg] at h1 h2 ⊢
  refine ⟨fun h => ?_, fun h h' => ?_⟩
  · obtain ⟨rfl, h'⟩ := h1 h
    simp_all
  · rcases h2 h h' with e | e
    · exact Or.inl (by rw [e])
    · right
      have hc := congrArg (fun π : Equiv.Perm (Fin r) => π j)
        (commute_finRotate_of_mem_zpowers g.2)
      simp only [Equiv.Perm.mul_apply] at hc
      rw [e, hc]

/-- The action of `ℤ/r = ⟨finRotate r⟩` on `C_{2r}^{*k}`. -/
@[instance_reducible]
def cycSpaceMulAction (n : ℕ) : MulAction (Subgroup.zpowers (finRotate r)) (CycSpace r n) :=
  letI := (joinCx r n).realizationMulAction (Subgroup.zpowers (finRotate r))
  { smul := fun g x => ⟨g • x.1, smul_mem_cycSpace g x.2⟩
    one_smul := fun x => Subtype.ext (one_smul _ x.1)
    mul_smul := fun g h x => Subtype.ext (mul_smul g h x.1) }

theorem cycSpaceMulAction_smul_val {n : ℕ} (g : Subgroup.zpowers (finRotate r))
    (x : CycSpace r n) :
    (letI := cycSpaceMulAction (r := r) n; (g • x : CycSpace r n)).1 =
      (letI := (joinCx r n).realizationMulAction (Subgroup.zpowers (finRotate r)); g • x.1) :=
  rfl

theorem continuousConstSMul_cycSpace (n : ℕ) :
    letI := cycSpaceMulAction (r := r) n
    ContinuousConstSMul (Subgroup.zpowers (finRotate r)) (CycSpace r n) := by
  let _ := cycSpaceMulAction (r := r) n
  let _ := (joinCx r n).realizationMulAction (Subgroup.zpowers (finRotate r))
  have := (joinCx r n).continuousConstSMul_realization (Subgroup.zpowers (finRotate r))
  exact ⟨fun g => ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩

/-! ### Cycles with a permutation per pair of coordinates

For Theorem 1.7 of arXiv:2310.17065: in the pair of coordinates `2b, 2b + 1` the labels `x` at
`2b` and `y` at `2b + 1` satisfy `x = y` or `x = s_b y` for a permutation `s_b` of the labels;
`s_b = finRotate r` is `cycPre`. If `s_b` is conjugate to `finRotate r`,
`τ_b s_b = finRotate r τ_b`, relabeling the labels of both coordinates of the pair by `τ_b` is an
isomorphism onto `cycPre` (it is not equivariant, which connectivity does not need). An odd number
`n + 1 = 2k + 1` of coordinates leaves the last coordinate unconstrained: the precomplex is then
`C_{2r}^{*k} * [r]`, `(2k − 1)`-connected. -/

/-- Two vertices of `[r]^{*N}` that may lie in a common face of the join of cycles with the
permutations `s`: different coordinates unless equal, and labels `x` at an even coordinate `2b`
and `y` at `2b + 1` satisfy `x = y` or `x = s b y`. -/
def PairOKPerm {N : ℕ} (s : ℕ → Equiv.Perm (Fin r)) (a b : Σ _ : Fin N, Fin r) : Prop :=
  (a.1 = b.1 → a = b) ∧
    ((b.1 : ℕ) = a.1 + 1 → (a.1 : ℕ) % 2 = 0 → a.2 = b.2 ∨ a.2 = s ((a.1 : ℕ) / 2) b.2)

/-- The precomplex of the join of the cycles with the permutations `s` in `[r]^{*(n+1)}`: nonempty
sets of vertices any two of which are `PairOKPerm s`. -/
def cycPermPre (r n : ℕ) (s : ℕ → Equiv.Perm (Fin r)) :
    PreAbstractSimplicialComplex (Σ _ : Fin (n + 1), Fin r) where
  faces := {σ | σ.Nonempty ∧ ∀ a ∈ σ, ∀ b ∈ σ, PairOKPerm s a b}
  isRelLowerSet_faces := by
    rintro σ ⟨hne, hσ⟩
    exact ⟨hne, fun τ hτ hτne => ⟨hτne, fun a ha b hb => hσ a (hτ ha) b (hτ hb)⟩⟩

theorem mem_cycPermPre {n : ℕ} {s : ℕ → Equiv.Perm (Fin r)}
    {σ : Finset (Σ _ : Fin (n + 1), Fin r)} :
    σ ∈ cycPermPre r n s ↔ σ.Nonempty ∧ ∀ a ∈ σ, ∀ b ∈ σ, PairOKPerm s a b :=
  Iff.rfl

theorem cycPermPre_le (n : ℕ) (s : ℕ → Equiv.Perm (Fin r)) :
    cycPermPre r n s ≤ (joinCx r n).toPreAbstractSimplicialComplex := by
  rintro σ ⟨hne, hσ⟩
  exact (TauCeti.mem_indexedJoin_iff).2 ⟨hne, fun a ha b hb h => (hσ a ha b hb).1 h⟩

/-- The relabeling `⟨v, i⟩ ↦ ⟨v, τ_{⌊v/2⌋} i⟩` of the vertices of `[r]^{*(n+1)}`. -/
def cycRelabel (n : ℕ) (τ : ℕ → Equiv.Perm (Fin r)) :
    (Σ _ : Fin (n + 1), Fin r) ↪ Σ _ : Fin (n + 1), Fin r where
  toFun a := ⟨a.1, τ ((a.1 : ℕ) / 2) a.2⟩
  inj' := by
    rintro ⟨v, i⟩ ⟨w, j⟩ h
    simp only [Sigma.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    rw [heq_iff_eq] at h2
    rw [(τ _).injective h2]

theorem pairOK_cycRelabel_iff {n : ℕ} {s τ : ℕ → Equiv.Perm (Fin r)}
    (hτ : ∀ b, τ b * s b = finRotate r * τ b) (a b : Σ _ : Fin (n + 1), Fin r) :
    PairOK (cycRelabel n τ a) (cycRelabel n τ b) ↔ PairOKPerm s a b := by
  obtain ⟨v, i⟩ := a
  obtain ⟨w, j⟩ := b
  simp only [PairOK, PairOKPerm, cycRelabel, Function.Embedding.coeFn_mk]
  refine and_congr ⟨fun h hvw => ?_, fun h hvw => ?_⟩ ⟨fun h hw hv => ?_, fun h hw hv => ?_⟩
  · subst hvw
    have := (cycRelabel n τ).injective (a₁ := ⟨v, i⟩) (a₂ := ⟨v, j⟩) (h rfl)
    exact this
  · subst hvw
    have := h rfl
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at this
    rw [this]
  · have h2 : (w : ℕ) / 2 = (v : ℕ) / 2 := by omega
    rw [h2] at h
    rcases h hw hv with e | e
    · exact Or.inl ((τ _).injective e)
    · right
      have hc := congrArg (fun π : Equiv.Perm (Fin r) => π j) (hτ ((v : ℕ) / 2))
      simp only [Equiv.Perm.mul_apply] at hc
      exact (τ _).injective (e.trans hc.symm)
  · have h2 : (w : ℕ) / 2 = (v : ℕ) / 2 := by omega
    rw [h2]
    rcases h hw hv with e | e
    · exact Or.inl (by rw [e])
    · right
      have hc := congrArg (fun π : Equiv.Perm (Fin r) => π j) (hτ ((v : ℕ) / 2))
      simp only [Equiv.Perm.mul_apply] at hc
      rw [e, hc]

/-- Relabeling by `τ` carries the cycles with the permutations `s` to `cycPre`. -/
theorem cycPermPre_map {n : ℕ} {s τ : ℕ → Equiv.Perm (Fin r)}
    (hτ : ∀ b, τ b * s b = finRotate r * τ b) :
    (cycPermPre r n s).map (cycRelabel n τ) = cycPre r n := by
  classical
  have hsurj : Function.Surjective (cycRelabel n τ) :=
    Finite.surjective_of_injective (cycRelabel n τ).injective
  refine SetLike.ext fun σ' => ?_
  rw [PreAbstractSimplicialComplex.mem_map_iff]
  constructor
  · rintro ⟨σ, ⟨hne, hσ⟩, rfl⟩
    refine ⟨hne.image _, ?_⟩
    simp only [mem_image]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact (pairOK_cycRelabel_iff hτ a b).2 (hσ a ha b hb)
  · rintro ⟨hne, hσ⟩
    refine ⟨σ'.preimage (cycRelabel n τ) (cycRelabel n τ).injective.injOn, ⟨?_, ?_⟩, ?_⟩
    · obtain ⟨a, ha⟩ := hne
      obtain ⟨x, rfl⟩ := hsurj a
      exact ⟨x, by simpa using ha⟩
    · intro a ha b hb
      simp only [mem_preimage] at ha hb
      exact (pairOK_cycRelabel_iff hτ a b).1 (hσ _ ha _ hb)
    · exact image_preimage_of_bijective σ' ⟨(cycRelabel n τ).injective, hsurj⟩

/-- With one coordinate, `cycPre` is the whole join `[r]`. -/
theorem cycPre_zero : cycPre r 0 = (joinCx r 0).toPreAbstractSimplicialComplex := by
  refine le_antisymm (cycPre_le 0) fun σ hσ => ?_
  obtain ⟨hne, hinj⟩ := TauCeti.mem_indexedJoin_iff.1 hσ
  refine ⟨hne, fun a ha b hb => ⟨fun h => hinj ha hb h, fun h _ => ?_⟩⟩
  have := b.1.isLt
  omega

/-- **`C_{2r}^{*m} * [r]` is `(2m − 1)`-connected**: the polyhedron of `cycPre r (2m)` in
`|[r]^{*(2m+1)}|` is `IsConnBelow (2m)`. -/
theorem isConnBelow_poly_cycPre_even (hr : 1 ≤ r) (m : ℕ) :
    IsConnBelow (2 * m) (poly (joinCx r (2 * m)) (cycPre r (2 * m))) := by
  classical
  induction m with
  | zero =>
    rw [Nat.mul_zero, cycPre_zero, isConnBelow_poly_self_iff]
    exact isConnBelow_joinCx hr
  | succ m ih =>
    have h := isConnBelow_poly_join (joinCx r 1) (joinCx r (2 * m)) (cycPre_le 1)
      (cycPre_le (2 * m)) (isConnBelow_poly_cycPre_one hr) ih
    have hle : ((cycPre r 1).join (cycPre r (2 * m))).map (cycEmb r (2 * m)) ≤
        (joinCx r (2 * m + 2)).toPreAbstractSimplicialComplex := by
      rw [cycPre_join_map]
      exact cycPre_le _
    have h' := (isConnBelow_poly_relabel (K := (joinCx r 1).join (joinCx r (2 * m)))
      (L := joinCx r (2 * m + 2)) _ (cycEmb r (2 * m))
      (by
        rw [AbstractSimplicialComplex.join_toPreAbstractSimplicialComplex]
        exact PreAbstractSimplicialComplex.join_mono (cycPre_le 1) (cycPre_le _)) hle).1 h
    rw [cycPre_join_map, show 1 + 2 * m + 1 = 2 * (m + 1) by ring] at h'
    exact h'

/-- The polyhedron of `cycPre r n` in `|[r]^{*(n+1)}|` is `IsConnBelow n`, that is,
`(n − 1)`-connected, for every `n`. -/
theorem isConnBelow_poly_cycPre_of_le (hr : 1 ≤ r) (n : ℕ) :
    IsConnBelow n (poly (joinCx r n) (cycPre r n)) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · exact isConnBelow_poly_cycPre_even hr m
  · exact isConnBelow_poly_cycPre hr m

/-- **Cycles with permutations conjugate to `finRotate r` are as connected as `cycPre`**: if
`τ_b s_b = finRotate r τ_b` for every `b`, the polyhedron of `cycPermPre r n s` in `|[r]^{*(n+1)}|`
is `IsConnBelow n`. Used for Theorem 1.7 of arXiv:2310.17065. -/
theorem isConnBelow_poly_cycPermPre (hr : 1 ≤ r) (n : ℕ) {s τ : ℕ → Equiv.Perm (Fin r)}
    (hτ : ∀ b, τ b * s b = finRotate r * τ b) :
    IsConnBelow n (poly (joinCx r n) (cycPermPre r n s)) := by
  classical
  rw [isConnBelow_poly_relabel (K := joinCx r n) (L := joinCx r n) (cycPermPre r n s)
    (cycRelabel n τ) (cycPermPre_le n s) (by rw [cycPermPre_map hτ]; exact cycPre_le n),
    cycPermPre_map hτ]
  exact isConnBelow_poly_cycPre_of_le hr n

/-- The points of the polyhedron of `cycPermPre r n s` in the deleted join model `J r n`. -/
def CycleJoinPerm (r n : ℕ) (s : ℕ → Equiv.Perm (Fin r)) : Set (Fin r → Fin (n + 1) → ℝ) :=
  {z | z ∈ J r n ∧ ∀ (i j : Fin r) (v w : Fin (n + 1)), z i v ≠ 0 → z j w ≠ 0 →
    (w : ℕ) = v + 1 → (v : ℕ) % 2 = 0 → i = j ∨ i = s ((v : ℕ) / 2) j}

theorem joinToJ_mem_CycleJoinPerm {n : ℕ} {s : ℕ → Equiv.Perm (Fin r)}
    {x : (joinCx r n).Realization} (hx : x ∈ poly (joinCx r n) (cycPermPre r n s)) :
    joinToJ x ∈ CycleJoinPerm r n s := by
  refine ⟨joinToJ_mem_J x, fun i j v w hi hj hw hv => ?_⟩
  rw [joinToJ_apply] at hi hj
  exact (hx.2 ⟨v, i⟩ (Finsupp.mem_support_iff.2 hi) ⟨w, j⟩ (Finsupp.mem_support_iff.2 hj)).2
    hw hv

/-- The polyhedron of `cycPermPre r n s`, a subspace of `|[r]^{*(n+1)}|`. -/
abbrev CycPermSpace (r n : ℕ) (s : ℕ → Equiv.Perm (Fin r)) : Type :=
  poly (joinCx r n) (cycPermPre r n s)

theorem smul_mem_cycPermSpace {n : ℕ} {s : ℕ → Equiv.Perm (Fin r)}
    (hs : ∀ b, s b * finRotate r = finRotate r * s b) (g : Subgroup.zpowers (finRotate r))
    {x : (joinCx r n).Realization} (hx : x ∈ poly (joinCx r n) (cycPermPre r n s)) :
    (letI := (joinCx r n).realizationMulAction (Subgroup.zpowers (finRotate r)); g • x) ∈
      poly (joinCx r n) (cycPermPre r n s) := by
  classical
  let _ := (joinCx r n).realizationMulAction (Subgroup.zpowers (finRotate r))
  rw [mem_poly, AbstractSimplicialComplex.realizationMulAction_smul_val,
    Finsupp.mapDomain_support_of_injective (MulAction.injective g)]
  obtain ⟨hne, hσ⟩ := hx
  refine ⟨hne.image _, ?_⟩
  simp only [mem_image]
  rintro _ ⟨⟨v, i⟩, ha, rfl⟩ _ ⟨⟨w, j⟩, hb, rfl⟩
  obtain ⟨h1, h2⟩ := hσ _ ha _ hb
  have hg : ∀ k : Fin r, g • k = (g : Equiv.Perm (Fin r)) k := fun _ => rfl
  simp only [Sigma.smul_mk, PairOKPerm, Sigma.mk.injEq, hg] at h1 h2 ⊢
  refine ⟨fun h => ?_, fun h h' => ?_⟩
  · obtain ⟨rfl, h'⟩ := h1 h
    simp_all
  · rcases h2 h h' with e | e
    · exact Or.inl (by rw [e])
    · right
      obtain ⟨k, hk⟩ := g.2
      have hc : (g : Equiv.Perm (Fin r)) * s ((v : ℕ) / 2) =
          s ((v : ℕ) / 2) * (g : Equiv.Perm (Fin r)) := by
        rw [← hk]
        exact ((Commute.zpow_left (hs ((v : ℕ) / 2)).symm k)).eq
      have := congrArg (fun π : Equiv.Perm (Fin r) => π j) hc
      simp only [Equiv.Perm.mul_apply] at this
      rw [e, this]

/-- The action of `ℤ/r = ⟨finRotate r⟩` on the polyhedron of `cycPermPre r n s`, for
permutations `s_b` commuting with `finRotate r`. -/
@[instance_reducible]
def cycPermSpaceMulAction (n : ℕ) {s : ℕ → Equiv.Perm (Fin r)}
    (hs : ∀ b, s b * finRotate r = finRotate r * s b) :
    MulAction (Subgroup.zpowers (finRotate r)) (CycPermSpace r n s) :=
  letI := (joinCx r n).realizationMulAction (Subgroup.zpowers (finRotate r))
  { smul := fun g x => ⟨g • x.1, smul_mem_cycPermSpace hs g x.2⟩
    one_smul := fun x => Subtype.ext (one_smul _ x.1)
    mul_smul := fun g h x => Subtype.ext (mul_smul g h x.1) }

theorem cycPermSpaceMulAction_smul_val {n : ℕ} {s : ℕ → Equiv.Perm (Fin r)}
    (hs : ∀ b, s b * finRotate r = finRotate r * s b) (g : Subgroup.zpowers (finRotate r))
    (x : CycPermSpace r n s) :
    (letI := cycPermSpaceMulAction n hs; (g • x : CycPermSpace r n s)).1 =
      (letI := (joinCx r n).realizationMulAction (Subgroup.zpowers (finRotate r)); g • x.1) :=
  rfl

theorem continuousConstSMul_cycPermSpace (n : ℕ) {s : ℕ → Equiv.Perm (Fin r)}
    (hs : ∀ b, s b * finRotate r = finRotate r * s b) :
    letI := cycPermSpaceMulAction n hs
    ContinuousConstSMul (Subgroup.zpowers (finRotate r)) (CycPermSpace r n s) := by
  let _ := cycPermSpaceMulAction n hs
  let _ := (joinCx r n).realizationMulAction (Subgroup.zpowers (finRotate r))
  have := (joinCx r n).continuousConstSMul_realization (Subgroup.zpowers (finRotate r))
  exact ⟨fun g => ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩

end TopComb

end
