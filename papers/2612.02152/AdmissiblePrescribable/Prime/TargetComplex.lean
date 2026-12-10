module

public import AdmissiblePrescribable.Prime.DomainJoin

@[expose] public section

/-!
# The target complex of the Dold argument (Blueprint App. C.2)

`targetCx r d hr` is the abstract simplicial complex `K` on the vertices `⟨j, i⟩`
(block `j ∈ [d] = Fin d`, label `i ∈ [r] = Fin r`) whose faces are the nonempty `σ` such that
every block slice `σ_j = {i | ⟨j, i⟩ ∈ σ}` is a proper subset of `[r]`. It is the join of `d`
copies of `∂Δ^{r-1}`.

* `targetCx_isSimplicialAction`: a group acting on the labels acts simplicially;
* `dimension_targetCx_le`: `dim K ≤ d (r - 1) - 1`;
* `targetCx_trivial_stabilizer`: for a prime `p` and the cyclic group
  `C_p = ⟨(0 1 ⋯ p-1)⟩ = Subgroup.zpowers (finRotate p)`, no `g ≠ 1` maps a face onto itself.
  By PaperLib, `C_p` then acts freely on `|K|`.
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable

variable {r d : ℕ}

/-- The target complex `K` (Blueprint C.2): faces are the nonempty sets of vertices `⟨j, i⟩`
all of whose block slices `σ_j` are proper subsets of `[r]`. -/
def targetCx (r d : ℕ) (hr : 2 ≤ r) : AbstractSimplicialComplex (Σ _ : Fin d, Fin r) where
  faces := {σ | σ.Nonempty ∧ ∀ j, ∃ i, (⟨j, i⟩ : Σ _ : Fin d, Fin r) ∉ σ}
  isRelLowerSet_faces := by
    rintro σ ⟨hne, hσ⟩
    refine ⟨hne, fun τ hτσ hτne => ⟨hτne, fun j => ?_⟩⟩
    obtain ⟨i, hi⟩ := hσ j
    exact ⟨i, fun h => hi (hτσ h)⟩
  singleton_mem w := by
    have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr hr
    refine ⟨singleton_nonempty w, fun j => ?_⟩
    obtain ⟨i, hi⟩ := exists_ne w.2
    refine ⟨i, fun h => hi ?_⟩
    rw [mem_singleton] at h
    rw [← h]

theorem mem_targetCx {hr : 2 ≤ r} {σ : Finset (Σ _ : Fin d, Fin r)} :
    σ ∈ targetCx r d hr ↔ σ.Nonempty ∧ ∀ j, ∃ i, (⟨j, i⟩ : Σ _ : Fin d, Fin r) ∉ σ :=
  Iff.rfl

/-- A group acting on the labels acts simplicially on `K` (Blueprint C.2). -/
instance targetCx_isSimplicialAction {G : Type*} [Group G] [MulAction G (Fin r)]
    {hr : 2 ≤ r} : (targetCx r d hr).IsSimplicialAction G := by
  refine ⟨fun g σ hσ => ?_⟩
  rw [mem_targetCx] at hσ ⊢
  refine ⟨hσ.1.map, fun j => ?_⟩
  obtain ⟨i, hi⟩ := hσ.2 j
  exact ⟨g • i, fun h => hi ((Finset.mem_map' _).mp h)⟩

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
  by_contra hg
  have : Fact p.Prime := ⟨hp⟩
  have htop := zpowers_eq_top_of_prime_card (natCard_zpowers_finRotate hp.two_le) hg
  obtain ⟨k, hk⟩ : ∃ k : ℕ, g ^ k =
      (⟨finRotate p, Subgroup.mem_zpowers _⟩ : Subgroup.zpowers (finRotate p)) := by
    have hc : (⟨finRotate p, Subgroup.mem_zpowers _⟩ : Subgroup.zpowers (finRotate p)) ∈
        Subgroup.zpowers g := htop ▸ Subgroup.mem_top _
    rw [← mem_powers_iff_mem_zpowers] at hc
    exact hc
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
  obtain ⟨⟨j, i₀⟩, hw⟩ := hσ.1
  obtain ⟨i, hi⟩ := hσ.2 j
  have hsupp : ∀ x : Fin p, finRotate p x ≠ x := fun x =>
    Equiv.Perm.mem_support.mp (by rw [support_finRotate_of_le hp.two_le]; exact mem_univ x)
  obtain ⟨m, hm⟩ := (isCycle_finRotate_of_le hp.two_le).exists_pow_eq (hsupp i₀) (hsupp i)
  apply hi
  have h := hinvk (k * m) ⟨j, i₀⟩ hw
  rw [pow_mul, hk, Sigma.smul_mk] at h
  convert h using 2
  rw [← hm]
  rfl

end AdmissiblePrescribable

end
