module

public import TopComb.Prime.DomainJoin

@[expose] public section

/-!
# The target complex of the Dold argument (Blueprint App. C.2)

`joinBoundaryCx α d` is the abstract simplicial complex on the vertices `⟨j, a⟩` (block
`j ∈ [d] = Fin d`, label `a ∈ α`) whose faces are the nonempty `σ` such that every block slice
`σ_j = {a | ⟨j, a⟩ ∈ σ}` is a proper subset of `α`: the join of `d` copies of the boundary of
the simplex on `α`. `targetCx r d hr` is the case `α = [r] = Fin r`, the join of `d` copies of
`∂Δ^{r-1}`.

* `joinBoundaryCx_isSimplicialAction`, `targetCx_isSimplicialAction`: a group acting on the
  labels acts simplicially;
* `joinBoundaryCx_trivial_stabilizer`: if some power of every `g ≠ 1` maps any label to any
  other, no `g ≠ 1` maps a face onto itself;
* `dimension_targetCx_le`: `dim K ≤ d (r - 1) - 1`;
* `targetCx_trivial_stabilizer`: for a prime `p` and the cyclic group
  `C_p = ⟨(0 1 ⋯ p-1)⟩ = Subgroup.zpowers (finRotate p)`, no `g ≠ 1` maps a face onto itself.
  By PaperLib, `C_p` then acts freely on `|K|`.
-/

noncomputable section

open Finset

namespace TopComb

variable {r d : ℕ}

section General

variable {α : Type*}

/-- The join of `d` copies of the boundary of the simplex on `α`: faces are the nonempty sets of
vertices `⟨j, a⟩` all of whose block slices `σ_j` are proper subsets of `α`. -/
def joinBoundaryCx (α : Type*) [Nontrivial α] (d : ℕ) :
    AbstractSimplicialComplex (Σ _ : Fin d, α) where
  faces := {σ | σ.Nonempty ∧ ∀ j, ∃ a, (⟨j, a⟩ : Σ _ : Fin d, α) ∉ σ}
  isRelLowerSet_faces := by
    rintro σ ⟨hne, hσ⟩
    refine ⟨hne, fun τ hτσ hτne => ⟨hτne, fun j => ?_⟩⟩
    obtain ⟨a, ha⟩ := hσ j
    exact ⟨a, fun h => ha (hτσ h)⟩
  singleton_mem w := by
    refine ⟨singleton_nonempty w, fun j => ?_⟩
    obtain ⟨a, ha⟩ := exists_ne w.2
    refine ⟨a, fun h => ha ?_⟩
    rw [mem_singleton] at h
    rw [← h]

variable [Nontrivial α]

theorem mem_joinBoundaryCx {σ : Finset (Σ _ : Fin d, α)} :
    σ ∈ joinBoundaryCx α d ↔ σ.Nonempty ∧ ∀ j, ∃ a, (⟨j, a⟩ : Σ _ : Fin d, α) ∉ σ :=
  Iff.rfl

/-- A group acting on the labels acts simplicially on `joinBoundaryCx α d`. -/
instance joinBoundaryCx_isSimplicialAction {G : Type*} [Group G] [MulAction G α] :
    (joinBoundaryCx α d).IsSimplicialAction G := by
  refine ⟨fun g σ hσ => ?_⟩
  rw [mem_joinBoundaryCx] at hσ ⊢
  refine ⟨hσ.1.map, fun j => ?_⟩
  obtain ⟨a, ha⟩ := hσ.2 j
  exact ⟨g • a, fun h => ha ((Finset.mem_map' _).mp h)⟩

/-- **Trivial stabilizers.** If some power of every `g ≠ 1` maps any label to any other, no
`g ≠ 1` maps a face of `joinBoundaryCx α d` onto itself: an invariant face would contain a whole
block. -/
theorem joinBoundaryCx_trivial_stabilizer {G : Type*} [Group G] [MulAction G α]
    (htr : ∀ g : G, g ≠ 1 → ∀ a b : α, ∃ k : ℕ, (g ^ k) • a = b) (g : G)
    {σ : Finset (Σ _ : Fin d, α)} (hσ : σ ∈ joinBoundaryCx α d)
    (hmap : σ.map ⟨(g • ·), MulAction.injective g⟩ = σ) : g = 1 := by
  by_contra hg
  have hinv : ∀ w ∈ σ, g • w ∈ σ := fun w hw => by
    rw [← hmap]
    exact Finset.mem_map_of_mem _ hw
  have hinvk : ∀ m : ℕ, ∀ w ∈ σ, (g ^ m) • w ∈ σ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro w hw
      rw [pow_succ', mul_smul]
      exact hinv _ (ih w hw)
  obtain ⟨⟨j, a₀⟩, hw⟩ := hσ.1
  obtain ⟨a, ha⟩ := hσ.2 j
  obtain ⟨k, hk⟩ := htr g hg a₀ a
  apply ha
  have h := hinvk k ⟨j, a₀⟩ hw
  rwa [Sigma.smul_mk, hk] at h

end General

/-- The target complex `K` (Blueprint C.2): faces are the nonempty sets of vertices `⟨j, i⟩`
all of whose block slices `σ_j` are proper subsets of `[r]`. -/
def targetCx (r d : ℕ) (hr : 2 ≤ r) : AbstractSimplicialComplex (Σ _ : Fin d, Fin r) :=
  have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr hr
  joinBoundaryCx (Fin r) d

theorem mem_targetCx {hr : 2 ≤ r} {σ : Finset (Σ _ : Fin d, Fin r)} :
    σ ∈ targetCx r d hr ↔ σ.Nonempty ∧ ∀ j, ∃ i, (⟨j, i⟩ : Σ _ : Fin d, Fin r) ∉ σ :=
  Iff.rfl

/-- A group acting on the labels acts simplicially on `K` (Blueprint C.2). -/
instance targetCx_isSimplicialAction {G : Type*} [Group G] [MulAction G (Fin r)]
    {hr : 2 ≤ r} : (targetCx r d hr).IsSimplicialAction G :=
  have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr hr
  joinBoundaryCx_isSimplicialAction

/-- A face has at most `r - 1` labels in each of the `d` blocks. -/
theorem card_le_of_mem_targetCx {hr : 2 ≤ r} {σ : Finset (Σ _ : Fin d, Fin r)}
    (hσ : σ ∈ targetCx r d hr) : σ.card ≤ d * (r - 1) := by
  classical
  have hσeq : σ = univ.sigma fun j => univ.filter fun i => (⟨j, i⟩ : Σ _ : Fin d, Fin r) ∈ σ := by
    ext ⟨j, i⟩
    simp
  rw [hσeq, card_sigma]
  calc ∑ j, (univ.filter fun i => (⟨j, i⟩ : Σ _ : Fin d, Fin r) ∈ σ).card
      ≤ ∑ _j : Fin d, (r - 1) := by
        refine sum_le_sum fun j _ => ?_
        obtain ⟨i, hi⟩ := hσ.2 j
        have hlt : (univ.filter fun i => (⟨j, i⟩ : Σ _ : Fin d, Fin r) ∈ σ).card <
            (univ : Finset (Fin r)).card :=
          card_lt_card (filter_ssubset.mpr ⟨i, mem_univ _, hi⟩)
        rw [card_univ, Fintype.card_fin] at hlt
        omega
    _ = d * (r - 1) := by simp

/-- `dim K ≤ d (r - 1) - 1` (Blueprint C.2). -/
theorem dimension_targetCx_le (hr : 2 ≤ r) :
    (targetCx r d hr).dimension ≤ ((d * (r - 1) - 1 : ℕ) : WithBot ℕ∞) := by
  rw [AbstractSimplicialComplex.dimension_le_iff]
  intro σ hσ
  have h := Nat.sub_le_sub_right (card_le_of_mem_targetCx hσ) 1
  exact_mod_cast h

/-- The cyclic group `C_p = ⟨(0 1 ⋯ p-1)⟩ ≤ 𝔖_p` has order `p`. -/
theorem natCard_zpowers_finRotate (hr : 2 ≤ r) :
    Nat.card (Subgroup.zpowers (finRotate r)) = r := by
  rw [Nat.card_zpowers, (isCycle_finRotate_of_le hr).orderOf, support_finRotate_of_le hr,
    card_univ, Fintype.card_fin]

/-- **Trivial stabilizers** (Blueprint C.2): for prime `p`, no `g ≠ 1` in
`C_p = ⟨finRotate p⟩` maps a face of `K` onto itself. If `g σ = σ`, then `σ` is invariant under
`⟨g⟩ = C_p`, which is transitive on `[p]`, so a nonempty slice would be all of `[p]`. -/
theorem targetCx_trivial_stabilizer {p : ℕ} (hp : p.Prime) (g : Subgroup.zpowers (finRotate p))
    {σ : Finset (Σ _ : Fin d, Fin p)} (hσ : σ ∈ targetCx p d hp.two_le)
    (hmap : σ.map ⟨(g • ·), MulAction.injective g⟩ = σ) : g = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Nontrivial (Fin p) := Fin.nontrivial_iff_two_le.mpr hp.two_le
  refine joinBoundaryCx_trivial_stabilizer (fun g hg i₀ i => ?_) g hσ hmap
  have htop := zpowers_eq_top_of_prime_card (natCard_zpowers_finRotate hp.two_le) hg
  obtain ⟨k, hk⟩ : ∃ k : ℕ, g ^ k =
      (⟨finRotate p, Subgroup.mem_zpowers _⟩ : Subgroup.zpowers (finRotate p)) := by
    have hc : (⟨finRotate p, Subgroup.mem_zpowers _⟩ : Subgroup.zpowers (finRotate p)) ∈
        Subgroup.zpowers g := htop ▸ Subgroup.mem_top _
    rw [← mem_powers_iff_mem_zpowers] at hc
    exact hc
  have hsupp : ∀ x : Fin p, finRotate p x ≠ x := fun x =>
    Equiv.Perm.mem_support.mp (by rw [support_finRotate_of_le hp.two_le]; exact mem_univ x)
  obtain ⟨m, hm⟩ := (isCycle_finRotate_of_le hp.two_le).exists_pow_eq (hsupp i₀) (hsupp i)
  refine ⟨k * m, ?_⟩
  rw [pow_mul, hk, ← hm]
  rfl

end TopComb

end
