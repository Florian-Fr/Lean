module

public import TopComb.Prime.TargetComplex

@[expose] public section

/-!
# The join sphere `(∂Δ_{p−1})^{*d}` with its free `ℤ/p`-action

For a prime `p`, the vertices are the pairs `⟨j, t⟩` with `j ∈ [d]` and `t ∈ ℤ/p`. The group
`ℤ/p`, written multiplicatively as `Cyc p`, acts by translation of the label `t`.

* `joinSphereCx p d m`: the faces with at most `m + 1` vertices of the join
  `TopComb.joinBoundaryCx (ZMod p) d` of `d` copies of the boundary of the simplex on `ℤ/p`
  (each block misses a label; `Prime/TargetComplex.lean`, where `targetCx` is the same join on
  `Fin p`, acted on by `finRotate p`). For `m ≥ d(p − 1) − 1` this is the
  whole join `J`, a triangulated sphere of dimension `n = d(p − 1) − 1`; for `m = n − 1` it is its
  `(n − 1)`-skeleton.
* `facet t = {⟨j, u⟩ | u ≠ t j}` for `t : [d] → ℤ/p`; every face of `J` lies in a facet
  (`exists_subset_facet`), and a face with `d(p − 1)` vertices is a facet (`eq_facet_of_card`).
* `joinSphereCx_isFreeAction`: `ℤ/p` acts freely on `|joinSphereCx p d m|`.
* `dimension_joinSphereCx_le`: `dim (joinSphereCx p d m) ≤ m`.
-/

noncomputable section

open Finset

namespace TopComb.JoinSphere

/-- The vertices `[d] × ℤ/p`. -/
abbrev Vert (p d : ℕ) := Σ _ : Fin d, ZMod p

/-- The cyclic group `ℤ/p`, written multiplicatively. -/
abbrev Cyc (p : ℕ) := Multiplicative (ZMod p)

variable {p d : ℕ} [Fact p.Prime]

theorem ofAdd_smul_vert (c : ZMod p) (v : Vert p d) :
    Multiplicative.ofAdd c • v = ⟨v.1, c + v.2⟩ := rfl

/-- The faces with at most `m + 1` vertices of `(∂Δ_{p−1})^{*d}`. -/
def joinSphereCx (p d m : ℕ) [Fact p.Prime] : AbstractSimplicialComplex (Vert p d) where
  faces := {σ | σ ∈ joinBoundaryCx (ZMod p) d ∧ σ.card ≤ m + 1}
  isRelLowerSet_faces := by
    rintro σ ⟨hσ, hc⟩
    exact ⟨(joinBoundaryCx (ZMod p) d).isRelLowerSet_faces hσ |>.1, fun τ hτσ hτne =>
      ⟨(joinBoundaryCx (ZMod p) d).isRelLowerSet_faces hσ |>.2 hτσ hτne,
        (card_le_card hτσ).trans hc⟩⟩
  singleton_mem w := ⟨(joinBoundaryCx (ZMod p) d).singleton_mem w, by simp⟩

variable {m : ℕ}

theorem mem_joinSphereCx {σ : Finset (Vert p d)} :
    σ ∈ joinSphereCx p d m ↔ σ.Nonempty ∧ (∀ j, ∃ t, (⟨j, t⟩ : Vert p d) ∉ σ) ∧ σ.card ≤ m + 1 :=
  and_assoc

/-- `ℤ/p` acts simplicially on `joinSphereCx p d m`. -/
instance joinSphereCx_isSimplicialAction : (joinSphereCx p d m).IsSimplicialAction (Cyc p) := by
  refine ⟨fun g σ hσ => ⟨AbstractSimplicialComplex.IsSimplicialAction.smul_mem g hσ.1, ?_⟩⟩
  rw [card_map]
  exact hσ.2

/-- The facet `{⟨j, u⟩ | u ≠ t j}` of `J`. -/
def facet (t : Fin d → ZMod p) : Finset (Vert p d) :=
  univ.sigma fun j => univ.erase (t j)

@[simp]
theorem mem_facet {t : Fin d → ZMod p} {v : Vert p d} : v ∈ facet t ↔ v.2 ≠ t v.1 := by
  obtain ⟨j, u⟩ := v
  simp [facet]

theorem card_facet (t : Fin d → ZMod p) : (facet t).card = d * (p - 1) := by
  simp [facet, card_sigma, card_erase_of_mem, ZMod.card]

/-- Every face of `J` lies in a facet. -/
theorem exists_subset_facet {σ : Finset (Vert p d)}
    (hσ : ∀ j, ∃ t, (⟨j, t⟩ : Vert p d) ∉ σ) : ∃ t, σ ⊆ facet t := by
  choose t ht using hσ
  refine ⟨t, fun v hv => mem_facet.mpr fun h => ht v.1 ?_⟩
  rw [← h]
  exact hv

/-- A face of `J` has at most `d(p − 1)` vertices. -/
theorem card_le_of_forall_exists_not_mem {σ : Finset (Vert p d)}
    (hσ : ∀ j, ∃ t, (⟨j, t⟩ : Vert p d) ∉ σ) : σ.card ≤ d * (p - 1) := by
  obtain ⟨t, ht⟩ := exists_subset_facet hσ
  exact (card_le_card ht).trans (card_facet t).le

/-- A face of `J` with `d(p − 1)` vertices is a facet. -/
theorem eq_facet_of_card {σ : Finset (Vert p d)}
    (hσ : ∀ j, ∃ t, (⟨j, t⟩ : Vert p d) ∉ σ) (hc : d * (p - 1) ≤ σ.card) :
    ∃ t, σ = facet t := by
  obtain ⟨t, ht⟩ := exists_subset_facet hσ
  exact ⟨t, eq_of_subset_of_card_le ht (by rw [card_facet]; exact hc)⟩

/-- Facets determine their index. -/
theorem facet_injective : Function.Injective (facet : (Fin d → ZMod p) → Finset (Vert p d)) := by
  intro s t hst
  funext j
  by_contra hne
  have h : (⟨j, t j⟩ : Vert p d) ∈ facet s := mem_facet.mpr (Ne.symm hne)
  rw [hst, mem_facet] at h
  exact h rfl

theorem facet_mem_joinSphereCx [NeZero d] (t : Fin d → ZMod p) (hm : d * (p - 1) ≤ m + 1) :
    facet t ∈ joinSphereCx p d m := by
  refine mem_joinSphereCx.mpr ⟨⟨⟨0, t 0 + 1⟩, mem_facet.mpr ?_⟩, fun j => ⟨t j, by simp⟩, ?_⟩
  · simp
  · rw [card_facet]; exact hm

/-- Translation of the facet index. -/
theorem smul_facet (c : ZMod p) (t : Fin d → ZMod p) :
    (facet t).map ⟨(Multiplicative.ofAdd c • ·), MulAction.injective _⟩ =
      facet (fun j => c + t j) := by
  ext ⟨j, u⟩
  simp only [mem_map, Function.Embedding.coeFn_mk, mem_facet]
  constructor
  · rintro ⟨⟨j', u'⟩, hu, h⟩
    rw [ofAdd_smul_vert] at h
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp h
    have h2 := eq_of_heq h2
    subst h2
    simpa using hu
  · intro hu
    refine ⟨⟨j, u - c⟩, by simpa [sub_eq_iff_eq_add, add_comm] using hu, ?_⟩
    rw [ofAdd_smul_vert]
    simp

/-- In `ZMod p` with `c ≠ 0`, every label is reached from `t` by adding multiples of `c`. -/
theorem exists_nsmul_add_eq {c : ZMod p} (hc : c ≠ 0) (t u : ZMod p) :
    ∃ k : ℕ, k • c + t = u := by
  refine ⟨((u - t) * c⁻¹).val, ?_⟩
  rw [nsmul_eq_mul, ZMod.natCast_val, ZMod.cast_id', id, mul_assoc, inv_mul_cancel₀ hc,
    mul_one, sub_add_cancel]

/-- **Trivial stabilizers.** No `g ≠ 1` maps a face of `joinSphereCx p d m` onto itself
(`TopComb.joinBoundaryCx_trivial_stabilizer`). -/
theorem joinSphereCx_trivial_stabilizer (g : Cyc p) {σ : Finset (Vert p d)}
    (hσ : σ ∈ joinSphereCx p d m)
    (hmap : σ.map ⟨(g • ·), MulAction.injective g⟩ = σ) : g = 1 := by
  refine joinBoundaryCx_trivial_stabilizer (fun g hg t u => ?_) g hσ.1 hmap
  have hc : Multiplicative.toAdd g ≠ 0 := fun h => hg (by rw [← ofAdd_toAdd g, h]; rfl)
  obtain ⟨k, hk⟩ := exists_nsmul_add_eq hc t u
  refine ⟨k, ?_⟩
  rw [← ofAdd_toAdd g, ← ofAdd_nsmul, ← hk]
  rfl

/-- `ℤ/p` acts freely on `|joinSphereCx p d m|`. -/
theorem joinSphereCx_isFreeAction :
    let _ := (joinSphereCx p d m).realizationMulAction (Cyc p)
    IsFreeAction (Cyc p) (joinSphereCx p d m).Realization :=
  AbstractSimplicialComplex.IsSimplicialAction.isFreeAction_realization_of_trivial_stabilizer
    (joinSphereCx p d m) (Cyc p) fun g _ hσ hmap => joinSphereCx_trivial_stabilizer g hσ hmap

/-- `dim (joinSphereCx p d m) ≤ m`. -/
theorem dimension_joinSphereCx_le : (joinSphereCx p d m).dimension ≤ (m : WithBot ℕ∞) := by
  rw [AbstractSimplicialComplex.dimension_le_iff]
  intro σ hσ
  have h : σ.card - 1 ≤ m := by have := hσ.2; omega
  exact_mod_cast h

end TopComb.JoinSphere

end
