module

public import TopComb.Connectivity.IJoin
public import TopComb.Tverberg.JoinTestMap
public import TopComb.Tverberg.NumberBasic

@[expose] public section

/-!
# The setting of §§2 and 4 of arXiv:2005.05251

* `corollary_2_4`: Corollary 2.4, Dold's theorem for `ℤ/p` acting on `(ℝ^n)^p` by shifting the
  copies, for any space with a continuous `ℤ/p`-action;
* `IsShiftInvariant`, `IsIndependent`: property (i) of §4 and the independent sets of
  property (ii), for a complex `Σ` on `[p] = Fin p`;
* `joinCoords S n`: the iterated join `Σ^{*(n+1)}` in coordinates `z j v` (`j ∈ [p]`, `v` a vertex
  of `Δ_n`), and `DiagonalProperty S n d`, property (iii) of §4 on it;
* the action of `ℤ/p` on the realization of `Σ^{*(n+1)}` (`iJoinSmul`), the coordinate map
  `iJoinCoords` to `joinCoords S n`, and `diagonalProperty_of_isConnBelow`: property (iii) holds
  when `|Σ^{*(n+1)}|` is `((p−1)(d+1) − 1)`-connected (Corollary 2.4);
* `Theorem11 q d`: the statement of Theorem 1.1 for `q` and `d`; `Corollary12 q`: the statement
  of Corollary 1.2 for `q`, on drawings of `K_{3q}` (`graphSkeleton`, `threeCycle`, `Surrounds`);
  `Conjecture_6_3`: Conjecture 6.3.
-/

noncomputable section

open Finset TopComb TopologicalSpace

namespace BeyondPrimePowers

variable {p : ℕ}

/-! ### Corollary 2.4 -/

/-- **Corollary 2.4** of arXiv:2005.05251: let `p` be a prime and let `X` be a
`((p−1)n − 1)`-connected space with a continuous action of `ℤ/p = ⟨(0 1 ⋯ p−1)⟩`. Every
continuous `ℤ/p`-map `X → (ℝ^n)^p`, for the action shifting the copies of `ℝ^n`, maps some point
to the diagonal. -/
theorem corollary_2_4 (hp : p.Prime) {n : ℕ} {X : Type} [TopologicalSpace X]
    [MulAction (Subgroup.zpowers (finRotate p)) X]
    [ContinuousConstSMul (Subgroup.zpowers (finRotate p)) X]
    (hX : IsConnBelow ((p - 1) * n) X) {f : X → Fin p → Fin n → ℝ} (hf : Continuous f)
    (hfe : ∀ (h : Subgroup.zpowers (finRotate p)) (x : X),
      f (h • x) = tupAct (h : Equiv.Perm (Fin p)) (f x)) :
    ∃ x, ∀ i j, f x i = f x j := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨x⟩ := hX.1
    exact ⟨x, fun i j => funext fun k => k.elim0⟩
  have hpos : 0 < (p - 1) * n := Nat.mul_pos (by have := hp.two_le; omega) hn
  have hconn : IsNConnected ((p - 1) * n - 1) X :=
    isConnBelow_succ_iff_isNConnected.1 (by rwa [Nat.sub_add_cancel hpos])
  obtain ⟨x, hx⟩ := exists_eq_zero_of_cyclic_map hp (g := fun x => pr (f x))
    (continuous_pr.comp hf) (fun x => pr_mem_W _) (fun h x => by rw [hfe, pr_tupAct]) hconn
  exact ⟨x, pr_eq_zero_iff.1 hx⟩

/-! ### Properties (i)–(iii) of §4 -/

/-- Property (i) of §4: `Σ` is invariant under the shift `j ↦ j + 1 mod p`. -/
def IsShiftInvariant (S : AbstractSimplicialComplex (Fin p)) : Prop :=
  ∀ σ ∈ S, σ.map (finRotate p).toEmbedding ∈ S

/-- An independent set of `Σ` (property (ii) of §4 asks for one of size `q`): no two of its
elements form an edge. -/
def IsIndependent (S : AbstractSimplicialComplex (Fin p)) (I : Finset (Fin p)) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ({i, j} : Finset (Fin p)) ∉ S

/-- The iterated join `Σ^{*(n+1)}` in coordinates: a point `x₁ * ⋯ * x_{n+1}` (`x_v ∈ |Σ|`, with
weights) is recorded as `z j v`, the coefficient of the label `j ∈ [p]` at the vertex `v` of
`Δ_n`. So `z ≥ 0` has total sum one, and for every `v` the labels `j` with `z j v ≠ 0` form a face
of `Σ` or no set. -/
def joinCoords (S : AbstractSimplicialComplex (Fin p)) (n : ℕ) :
    Set (Fin p → Fin (n + 1) → ℝ) :=
  {z | (∀ j v, 0 ≤ z j v) ∧ ∑ j, ∑ v, z j v = 1 ∧
    ∀ v, (univ.filter fun j => z j v ≠ 0).Nonempty → (univ.filter fun j => z j v ≠ 0) ∈ S}

/-- Property (iii) of §4: every continuous map `Σ^{*(n+1)} → (ℝ^{d+1})^p` that is equivariant for
the shift of `[p]` and of the `p` copies of `ℝ^{d+1}` maps some point to the diagonal. -/
def DiagonalProperty (S : AbstractSimplicialComplex (Fin p)) (n d : ℕ) : Prop :=
  ∀ g : (Fin p → Fin (n + 1) → ℝ) → Fin p → Fin (d + 1) → ℝ, ContinuousOn g (joinCoords S n) →
    (∀ z ∈ joinCoords S n, ∀ k : ℕ,
      g (tupAct (finRotate p ^ k) z) = tupAct (finRotate p ^ k) (g z)) →
    ∃ z ∈ joinCoords S n, ∀ i j, g z i = g z j

theorem joinCoords_subset_simplexJoin (S : AbstractSimplicialComplex (Fin p)) (n : ℕ) :
    joinCoords S n ⊆ SimplexJoin p n := fun _ hz => ⟨hz.1, hz.2.1⟩

/-- A shift-invariant complex is invariant under every power of the shift. -/
theorem IsShiftInvariant.pow {S : AbstractSimplicialComplex (Fin p)} (hS : IsShiftInvariant S)
    (k : ℕ) : ∀ σ ∈ S, σ.map (finRotate p ^ k).toEmbedding ∈ S := by
  induction k with
  | zero =>
    intro σ hσ
    convert hσ
    ext v
    exact Finset.mem_map_equiv
  | succ k ih =>
    intro σ hσ
    have h := hS _ (ih σ hσ)
    rw [Finset.map_map] at h
    convert h using 2
    ext v
    simp [pow_succ']

/-- A shift-invariant complex is invariant under every element of `ℤ/p = ⟨(0 1 ⋯ p−1)⟩`. -/
theorem IsShiftInvariant.mem_zpowers {S : AbstractSimplicialComplex (Fin p)}
    (hS : IsShiftInvariant S) {h : Equiv.Perm (Fin p)} (hh : h ∈ Subgroup.zpowers (finRotate p))
    {σ : Finset (Fin p)} (hσ : σ ∈ S) : σ.map h.toEmbedding ∈ S := by
  obtain ⟨k, rfl⟩ := mem_powers_iff_mem_zpowers.2 hh
  exact hS.pow k σ hσ

theorem tupAct_mem_joinCoords {S : AbstractSimplicialComplex (Fin p)} (hS : IsShiftInvariant S)
    {n : ℕ} {h : Equiv.Perm (Fin p)} (hh : h ∈ Subgroup.zpowers (finRotate p))
    {z : Fin p → Fin (n + 1) → ℝ} (hz : z ∈ joinCoords S n) : tupAct h z ∈ joinCoords S n := by
  refine ⟨fun j v => hz.1 _ v, ?_, fun v hne => ?_⟩
  · rw [← hz.2.1]
    exact Equiv.sum_comp h.symm fun j => ∑ v, z j v
  · have he : (univ.filter fun j => tupAct h z j v ≠ 0) =
        (univ.filter fun j => z j v ≠ 0).map h.toEmbedding := by
      ext j
      rw [Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, tupAct_apply]
    rw [he] at hne ⊢
    exact hS.mem_zpowers hh (hz.2.2 v (Finset.map_nonempty.1 hne))

/-! ### The action of `ℤ/p` on `|Σ^{*(n+1)}|` -/

section Action

variable (S : AbstractSimplicialComplex (Fin p)) (n : ℕ)

/-- The iterated join `Σ^{*(n+1)}` on the vertices `⟨v, j⟩` (vertex `v` of `Δ_n`, label `j`). -/
abbrev joinPow : AbstractSimplicialComplex (Σ _ : Fin (n + 1), Fin p) :=
  iJoin fun _ : Fin (n + 1) => S

variable {S n}

/-- For a shift-invariant `Σ`, the shift of the labels acts simplicially on `Σ^{*(n+1)}`. -/
theorem isSimplicialAction_joinPow (hS : IsShiftInvariant S) :
    (joinPow S n).IsSimplicialAction (Subgroup.zpowers (finRotate p)) := by
  classical
  refine ⟨fun g σ hσ => ?_⟩
  obtain ⟨hne, hfib⟩ := hσ
  refine ⟨hne.map, fun v => ?_⟩
  have he : fiber (σ.map ⟨(g • ·), MulAction.injective g⟩) v =
      (fiber σ v).map (g : Equiv.Perm (Fin p)).toEmbedding := by
    ext j
    simp only [mem_fiber, Finset.mem_map, Function.Embedding.coeFn_mk, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨⟨w, i⟩, hi, he⟩
      rw [Sigma.smul_mk, Sigma.mk.injEq] at he
      obtain ⟨rfl, he⟩ := he
      exact ⟨i, hi, eq_of_heq he⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨v, i⟩, hi, rfl⟩
  rw [he]
  rcases hfib v with h | h
  · exact Or.inl (by rw [h]; rfl)
  · exact Or.inr (hS.mem_zpowers g.2 h)

/-- The action of `ℤ/p` on `|Σ^{*(n+1)}|`, for a shift-invariant `Σ`. -/
@[instance_reducible]
def iJoinSmul (hS : IsShiftInvariant S) :
    MulAction (Subgroup.zpowers (finRotate p)) (joinPow S n).Realization :=
  haveI := isSimplicialAction_joinPow (n := n) hS
  (joinPow S n).realizationMulAction (Subgroup.zpowers (finRotate p))

theorem continuousConstSMul_iJoinSmul (hS : IsShiftInvariant S) :
    letI := iJoinSmul (n := n) hS
    ContinuousConstSMul (Subgroup.zpowers (finRotate p)) (joinPow S n).Realization :=
  haveI := isSimplicialAction_joinPow (n := n) hS
  (joinPow S n).continuousConstSMul_realization (Subgroup.zpowers (finRotate p))

/-- The coordinates `z j v = x_{⟨v, j⟩}` of a point of `|Σ^{*(n+1)}|`. -/
def iJoinCoords (x : (joinPow S n).Realization) : Fin p → Fin (n + 1) → ℝ :=
  fun j v => x.1 ⟨v, j⟩

theorem continuous_iJoinCoords : Continuous (iJoinCoords (S := S) (n := n)) :=
  continuous_pi fun j => continuous_pi fun v =>
    (continuous_apply (⟨v, j⟩ : Σ _ : Fin (n + 1), Fin p)).comp
      (AbstractSimplicialComplex.continuous_realization_coe _)

theorem iJoinCoords_mem (x : (joinPow S n).Realization) : iJoinCoords x ∈ joinCoords S n := by
  classical
  refine ⟨fun j v => AbstractSimplicialComplex.Realization.nonneg _ x _, ?_, fun v hne => ?_⟩
  · have h := AbstractSimplicialComplex.Realization.sum_eq_one _ x
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sigma] at h
    rw [Finset.sum_comm]
    exact h
  · have hσ := AbstractSimplicialComplex.support_mem _ x
    have he : (univ.filter fun j => iJoinCoords x j v ≠ 0) = fiber x.1.support v := by
      ext j
      rw [Finset.mem_filter, mem_fiber, Finsupp.mem_support_iff]
      simp only [Finset.mem_univ, true_and, iJoinCoords]
    rw [he] at hne ⊢
    rcases hσ.2 v with h | h
    · exact absurd h (Finset.nonempty_iff_ne_empty.1 hne)
    · exact h

theorem iJoinCoords_smul (hS : IsShiftInvariant S) (g : Subgroup.zpowers (finRotate p))
    (x : (joinPow S n).Realization) :
    iJoinCoords (letI := iJoinSmul (n := n) hS; g • x) =
      tupAct (g : Equiv.Perm (Fin p)) (iJoinCoords x) := by
  have := isSimplicialAction_joinPow (n := n) hS
  funext j v
  have hv : (⟨v, j⟩ : Σ _ : Fin (n + 1), Fin p) = g • ⟨v, g⁻¹ • j⟩ := by
    rw [Sigma.smul_mk, smul_inv_smul]
  simp only [iJoinCoords, tupAct_apply]
  rw [AbstractSimplicialComplex.realizationMulAction_smul_val, hv,
    Finsupp.mapDomain_apply_of_injective (MulAction.injective g)]
  rfl

/-- **Property (iii) from connectivity** (arXiv:2005.05251, §4, with Corollary 2.4): for `p`
prime and a shift-invariant `Σ` on `[p]` such that `|Σ^{*(n+1)}|` is `((p−1)(d+1) − 1)`-connected,
`Σ` has property (iii). -/
theorem diagonalProperty_of_isConnBelow (hp : p.Prime) (hS : IsShiftInvariant S) {d : ℕ}
    (h : IsConnBelow ((p - 1) * (d + 1)) (joinPow S n).Realization) :
    DiagonalProperty S n d := by
  intro g hg hge
  let := iJoinSmul (n := n) hS
  have := continuousConstSMul_iJoinSmul (n := n) hS
  obtain ⟨x, hx⟩ := corollary_2_4 hp h (f := fun x => g (iJoinCoords x))
    (hg.comp_continuous continuous_iJoinCoords iJoinCoords_mem) (fun h x => by
      obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.2 h.2
      rw [iJoinCoords_smul hS, ← hk]
      exact hge _ (iJoinCoords_mem x) k)
  exact ⟨_, iJoinCoords_mem x, hx⟩

end Action

/-! ### The statements of Theorem 1.1, Corollary 1.2 and Conjecture 6.3 -/

/-- The statement of **Theorem 1.1** of arXiv:2005.05251 for `q` and `d`: every continuous map
`Δ_{q(d+1)−1} → ℝ^d` maps some `q` pairwise disjoint faces to sets with a common point. -/
def Theorem11 (q d : ℕ) : Prop := TverbergAt q d (q * (d + 1) - 1)

/-- The complete graph `K_{N+1}` as the `1`-skeleton of `Δ_N`: the points of `Δ_N` with at most
two nonzero coordinates. A drawing of `K_{N+1}` in the plane is a map on this set. -/
def graphSkeleton (N : ℕ) : Set (Fin (N + 1) → ℝ) := {x | x ∈ Simplex N ∧ #(supp x) ≤ 2}

/-- The `3`-cycle of `K_{N+1}` on a set `T` of three vertices: the three edges of the face `T`
of `Δ_N`. -/
def threeCycle {N : ℕ} (T : Finset (Fin (N + 1))) : Set (Fin (N + 1) → ℝ) :=
  {x | x ∈ face T ∧ #(supp x) ≤ 2}

/-- A set `C` of the plane surrounds the point `y` if `y` lies on `C` or in a bounded component of
the complement of `C`. For a Jordan curve `C` this is the closed region bounded by `C`. -/
def Surrounds (C : Set (Fin 2 → ℝ)) (y : Fin 2 → ℝ) : Prop :=
  y ∈ C ∨ Bornology.IsBounded (connectedComponentIn Cᶜ y)

/-- The statement of **Corollary 1.2** of arXiv:2005.05251 for `q`: for every drawing of `K_{3q}`
in the plane in which every `3`-cycle is embedded, there are `q` vertex-disjoint `3`-cycles that
surround a common point. A drawing is a map on the `1`-skeleton of `Δ_{3q−1}`; a `3`-cycle is
embedded if the map is injective on it. This definition records the statement, not a theorem. -/
def Corollary12 (q : ℕ) : Prop :=
  ∀ f : (Fin (3 * q - 1 + 1) → ℝ) → Fin 2 → ℝ, ContinuousOn f (graphSkeleton (3 * q - 1)) →
    (∀ T : Finset (Fin (3 * q - 1 + 1)), #T = 3 → Set.InjOn f (threeCycle T)) →
    ∃ σ : Fin q → Finset (Fin (3 * q - 1 + 1)), (∀ i, #(σ i) = 3) ∧
      (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ∃ y, ∀ i, Surrounds (f '' threeCycle (σ i)) y

/-- **Conjecture 6.3** of arXiv:2005.05251 (Bárány–Larman, in topological form): for `q ≥ 2`,
`d ≥ 1`, pairwise disjoint sets `C₁, …, C_{d+1}` of `q` vertices each of `Δ_{q(d+1)−1}` and every
continuous map `f : Δ_{q(d+1)−1} → ℝ^d`, there are `q` pairwise disjoint faces, each with at most
one vertex in every `Cⱼ`, whose images under `f` meet. This definition records the conjecture, not
a theorem. -/
def Conjecture_6_3 : Prop :=
  ∀ q d : ℕ, 2 ≤ q → 1 ≤ d →
    ∀ C : Fin (d + 1) → Finset (Fin (q * (d + 1) - 1 + 1)), (∀ j, (C j).card = q) →
      (∀ j k, j ≠ k → Disjoint (C j) (C k)) →
      ∀ f : (Fin (q * (d + 1) - 1 + 1) → ℝ) → Fin d → ℝ,
        ContinuousOn f (Simplex (q * (d + 1) - 1)) →
        ∃ σ : Fin q → Finset (Fin (q * (d + 1) - 1 + 1)), (∀ i, (σ i).Nonempty) ∧
          (∀ i j, i ≠ j → Disjoint (σ i) (σ j)) ∧ ImagesMeet f σ ∧
          ∀ i j, (σ i ∩ C j).card ≤ 1

end BeyondPrimePowers

end
