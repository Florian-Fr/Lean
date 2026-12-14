module

public import BeyondPrimePowers.Basic
public import BeyondPrimePowers.JoinConnectivity
public import TopComb.Tverberg.NumberLower

@[expose] public section

/-!
# Section 4: sparse, symmetric, highly connected complexes

* `theorem_4_3`: Theorem 4.3, a constrained Tverberg theorem from properties (i) and (iii): `p`
  faces of `Δ_n` with meeting images such that the labels `j` of the faces containing a vertex
  form a face of `Σ`;
* `corollary_4_4`: Corollary 4.4, `q` pairwise disjoint faces of `Δ_{n−1}` with meeting images
  from properties (i)–(iii), for `q < p`;
* `theorem_4_5_le`: Theorem 4.5, the bound shown by its proof: for all large primes `p`, a
  shift-invariant `(p/q − o(p))`-connected complex on `[p]` has no independent set of size `q + 1`.

The counting argument of Corollary 4.4 is `exists_disjoint_shift`: some rotation of an independent
set of size `q` misses a given face, as `p` is a prime and `2 ≤ q < p`.
-/

noncomputable section

open Finset TopComb TopologicalSpace

namespace BeyondPrimePowers

variable {p : ℕ}

/-- **Theorem 4.3** of arXiv:2005.05251: let `p` be a prime, `d, n ≥ 1`, and let `Σ` on `[p]`
have properties (i) and (iii). For every map `f : Δ_n → ℝ^d` there are `p` nonempty faces
`σ₁, …, σ_p` of `Δ_n` with `f(σ₁) ∩ ⋯ ∩ f(σ_p) ≠ ∅` such that for every vertex `v` of `Δ_n`
the set `{j | v ∈ σⱼ}` is a face of `Σ` (or empty). -/
theorem theorem_4_3 {n d : ℕ} (_hp : p.Prime) (_hd : 1 ≤ d) (_hn : 1 ≤ n)
    {S : AbstractSimplicialComplex (Fin p)} (_hS : IsShiftInvariant S)
    (hiii : DiagonalProperty S n d) {f : (Fin (n + 1) → ℝ) → Fin d → ℝ}
    (hf : ContinuousOn f (Simplex n)) :
    ∃ σ : Fin p → Finset (Fin (n + 1)), (∀ j, (σ j).Nonempty) ∧ ImagesMeet f σ ∧
      ∀ v, (univ.filter fun j => v ∈ σ j).Nonempty → (univ.filter fun j => v ∈ σ j) ∈ S := by
  obtain ⟨z, hz, heq⟩ := hiii (simplexJoinTestMap f)
    ((continuousOn_simplexJoinTestMap hf).mono (joinCoords_subset_simplexJoin S n))
    (fun z _ k => simplexJoinTestMap_tupAct _ f z)
  obtain ⟨hne, hmeet⟩ :=
    imagesMeet_of_simplexJoinTestMap_eq (joinCoords_subset_simplexJoin S n hz) heq
  refine ⟨fun j => supp (z j), hne, hmeet, fun v hv => ?_⟩
  have he : (univ.filter fun j => v ∈ supp (z j)) = univ.filter fun j => z j v ≠ 0 := by
    ext j
    rw [Finset.mem_filter, Finset.mem_filter, mem_supp]
  rw [he] at hv ⊢
  exact hz.2.2 v hv

/-! ### The counting argument of Corollary 4.4 -/

/-- The `k`-th power of the shift adds `k`. -/
theorem finRotate_pow_val_apply (k i : Fin p) : (finRotate p ^ k.val) i = i + k := by
  rw [Equiv.Perm.coe_pow, ← finCycle_eq_finRotate_iterate, finCycle_apply]

/-- A rotated independent set is independent, for a shift-invariant complex. -/
theorem IsIndependent.map_pow {S : AbstractSimplicialComplex (Fin p)} (hS : IsShiftInvariant S)
    {I : Finset (Fin p)} (hI : IsIndependent S I) (k : ℕ) :
    IsIndependent S (I.map (finRotate p ^ k).toEmbedding) := by
  intro a ha b hb hab habS
  obtain ⟨a', ha', rfl⟩ := Finset.mem_map.1 ha
  obtain ⟨b', hb', rfl⟩ := Finset.mem_map.1 hb
  refine hI a' ha' b' hb' (fun h => hab (by rw [h])) ?_
  have h := hS.mem_zpowers (Subgroup.inv_mem _ (Subgroup.npow_mem_zpowers (finRotate p) k)) habS
  convert h using 1
  simp [Finset.map_insert]

/-- **The counting argument of Corollary 4.4** (arXiv:2005.05251): for `p` prime, `2 ≤ q < p`, an
independent set `I` of size `q` of a shift-invariant `Σ` on `[p]` and a face `T` of `Σ`, some
rotation `λ^k I` misses `T`. Otherwise each rotation meets `T` in exactly one point, so
`p = q |T|`. -/
theorem exists_disjoint_shift (hp : p.Prime) {q : ℕ} (hq : 2 ≤ q) (hqp : q < p)
    {S : AbstractSimplicialComplex (Fin p)} (hS : IsShiftInvariant S) {I : Finset (Fin p)}
    (hIc : I.card = q) (hI : IsIndependent S I) {T : Finset (Fin p)} (hT : T ∈ S) :
    ∃ k : Fin p, Disjoint (I.map (finRotate p ^ k.val).toEmbedding) T := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  by_contra hcon
  push Not at hcon
  -- Each rotation of `I` meets the face `T` in exactly one point.
  have hone : ∀ k : Fin p, (I.map (finRotate p ^ k.val).toEmbedding ∩ T).card = 1 := by
    intro k
    refine le_antisymm (Finset.card_le_one.2 fun a ha b hb => ?_)
      (Finset.card_pos.2 (Finset.not_disjoint_iff_nonempty_inter.1 (hcon k)))
    by_contra hab
    rw [Finset.mem_inter] at ha hb
    refine hI.map_pow hS k.val a ha.1 b hb.1 hab
      (S.isRelLowerSet_faces.mem_of_le hT (fun x hx => ?_) (Finset.insert_nonempty _ _))
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ha.2
    · exact hb.2
  -- Counting the pairs `(i, k)` with `i + k ∈ T` in two ways gives `p = q |T|`.
  have hcount : ∀ k : Fin p, (I.map (finRotate p ^ k.val).toEmbedding ∩ T).card =
      ∑ i ∈ I, if i + k ∈ T then 1 else 0 := by
    intro k
    have he : I.map (finRotate p ^ k.val).toEmbedding ∩ T =
        (I.filter fun i => (finRotate p ^ k.val) i ∈ T).map (finRotate p ^ k.val).toEmbedding := by
      rw [← Finset.filter_mem_eq_inter, Finset.filter_map]
      rfl
    rw [he, Finset.card_map, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [finRotate_pow_val_apply]
  have hrow : ∀ i : Fin p, (∑ k : Fin p, if i + k ∈ T then 1 else 0) = T.card := by
    intro i
    refine (Equiv.sum_comp (Equiv.addLeft i) (fun k => if k ∈ T then (1 : ℕ) else 0)).trans ?_
    rw [Finset.sum_boole]
    simp
  have hsum : p = q * T.card :=
    calc p = ∑ k : Fin p, (I.map (finRotate p ^ k.val).toEmbedding ∩ T).card := by simp [hone]
      _ = ∑ k : Fin p, ∑ i ∈ I, if i + k ∈ T then 1 else 0 :=
        Finset.sum_congr rfl fun k _ => hcount k
      _ = ∑ i ∈ I, ∑ k : Fin p, if i + k ∈ T then 1 else 0 := Finset.sum_comm
      _ = ∑ _i ∈ I, T.card := Finset.sum_congr rfl fun i _ => hrow i
      _ = q * T.card := by rw [Finset.sum_const, hIc, smul_eq_mul]
  rcases hp.eq_one_or_self_of_dvd q ⟨_, hsum⟩ with h | h <;> omega

/-! ### Corollary 4.4 and Theorem 4.5 -/

/-- **Corollary 4.4** of arXiv:2005.05251: let `p` be a prime, `d, n ≥ 1`, `2 ≤ q < p`, and let
`Σ` on `[p]` have properties (i), (ii) (an independent set of size `q`) and (iii). Then every map
`Δ_{n−1} → ℝ^d` maps some `q` pairwise disjoint faces to sets with a common point. -/
theorem corollary_4_4 {q n d : ℕ} (hp : p.Prime) (hd : 1 ≤ d) (hq : 2 ≤ q) (hqp : q < p)
    (hn : 1 ≤ n) {S : AbstractSimplicialComplex (Fin p)} (hS : IsShiftInvariant S)
    (hI : ∃ I : Finset (Fin p), I.card = q ∧ IsIndependent S I)
    (hiii : DiagonalProperty S n d) : TverbergAt q d (n - 1) := by
  classical
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨I, hIc, hI⟩ := hI
  intro f hf
  -- Extend `f` to `Δ_{N+1}` through the projection forgetting the dummy vertex `v⁺`.
  obtain ⟨g, hg, hgf⟩ := exists_continuous_extension (isClosed_Simplex N) hf
  let ρ : (Fin (N + 1 + 1) → ℝ) → Fin (N + 1) → ℝ := fun x v => x v.castSucc
  have hρ : Continuous ρ := by fun_prop
  obtain ⟨σ, -, ⟨y, hy⟩, hface⟩ :=
    theorem_4_3 hp hd hn hS hiii (f := g ∘ ρ) (hg.comp hρ).continuousOn
  choose x hx hxy using hy
  -- Some rotation `I'` of `I` avoids the labels of the faces containing `v⁺`.
  let T := univ.filter fun j => Fin.last (N + 1) ∈ σ j
  obtain ⟨k, hk⟩ : ∃ k : Fin p, Disjoint (I.map (finRotate p ^ k.val).toEmbedding) T := by
    by_cases hT : T.Nonempty
    · exact exists_disjoint_shift hp hq hqp hS hIc hI (hface _ hT)
    · exact ⟨⟨0, hp.pos⟩, by
        rw [Finset.not_nonempty_iff_eq_empty.1 hT]
        exact Finset.disjoint_empty_right _⟩
  set I' := I.map (finRotate p ^ k.val).toEmbedding with hI'
  have hI'c : I'.card = q := by rw [hI', Finset.card_map, hIc]
  have hI'i : IsIndependent S I' := hI.map_pow hS k.val
  let e : Fin q → Fin p := fun i => I'.orderEmbOfFin hI'c i
  have heI : ∀ i, e i ∈ I' := fun i => I'.orderEmbOfFin_mem hI'c i
  have heinj : Function.Injective e := (I'.orderEmbOfFin hI'c).injective
  have hlast : ∀ i, x (e i) (Fin.last (N + 1)) = 0 := fun i => by
    by_contra h
    exact Finset.disjoint_left.1 hk (heI i)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, (hx (e i)).2 (mem_supp.2 h)⟩)
  have hρS : ∀ i, ρ (x (e i)) ∈ Simplex N := fun i => by
    refine ⟨fun v => (hx (e i)).1.1 _, ?_⟩
    have h := (hx (e i)).1.2
    rw [Fin.sum_univ_castSucc, hlast i, add_zero] at h
    exact h
  have hsub : ∀ i v, v ∈ supp (ρ (x (e i))) → v.castSucc ∈ σ (e i) :=
    fun i v hv => by
      have h : ρ (x (e i)) v ≠ 0 := mem_supp.1 hv
      exact (hx (e i)).2 (mem_supp.2 h)
  refine ⟨fun i => supp (ρ (x (e i))), fun i => supp_nonempty_of_mem_Simplex (hρS i),
    fun i i' hii' => Finset.disjoint_left.2 fun v hv hv' => ?_, y,
    fun i => ⟨ρ (x (e i)), mem_face_supp (hρS i), ?_⟩⟩
  · -- A common vertex would make `{e i, e i'}` an edge of `Σ` inside `I'`.
    have h1 := hsub i v hv
    have h2 := hsub i' v hv'
    have hmem := hface v.castSucc ⟨e i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩⟩
    refine hI'i (e i) (heI i) (e i') (heI i') (fun h => hii' (heinj h))
      (S.isRelLowerSet_faces.mem_of_le hmem (fun j hj => ?_) (Finset.insert_nonempty _ _))
    rw [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩
  · rw [← hgf (hρS i)]
    exact hxy (e i)

/-- **Theorem 4.5** of arXiv:2005.05251, the bound shown by its proof: let `q ≥ 2` and let `e` be
`o(p)`. For every sufficiently large prime `p`, every shift-invariant complex `Σ` on `[p]` that is
`(p/q − e(p))`-connected (that is, `IsConnBelow m` with `p/q − e(p) ≤ m − 1`) has no independent
set of more than `q` elements. -/
theorem theorem_4_5_le {q : ℕ} (hq : 2 ≤ q) {e : ℕ → ℝ}
    (he : e =o[Filter.atTop] fun p => (p : ℝ)) :
    ∀ᶠ p : ℕ in Filter.atTop, p.Prime → ∀ S : AbstractSimplicialComplex (Fin p),
      IsShiftInvariant S → ∀ m : ℕ, IsConnBelow m S.Realization →
      (p : ℝ) / q - e p ≤ (m : ℝ) - 1 → ∀ I : Finset (Fin p), IsIndependent S I → I.card ≤ q := by
  classical
  filter_upwards [remark_4_2 (d := 1) (n := q * (1 + 1)) (by omega) le_rfl he,
    Filter.eventually_gt_atTop (q + 1)] with p hconn hpq hp S hS m hm hmq I hI
  by_contra hcard
  push Not at hcard
  obtain ⟨J, hJI, hJc⟩ := Finset.exists_subset_card_eq (show q + 1 ≤ I.card by omega)
  have hJ : IsIndependent S J := fun i hi j hj => hI i (hJI hi) j (hJI hj)
  have hiii : DiagonalProperty S (q * (1 + 1)) 1 :=
    diagonalProperty_of_isConnBelow hp hS ((hconn S m hm hmq).mono (by
      have := Nat.mul_le_mul_right (1 + 1) (Nat.sub_le p 1)
      omega))
  have h := corollary_4_4 hp le_rfl (by omega) hpq (by omega) hS ⟨J, hJc, hJ⟩ hiii
  exact not_tverbergAt_of_lt (by
    have : q * (1 + 1) - 1 < q * (1 + 1) := by omega
    simpa using this) h

end BeyondPrimePowers

end
