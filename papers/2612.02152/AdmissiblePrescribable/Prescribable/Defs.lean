module

public import AdmissiblePrescribable.Spaces.Deleted

@[expose] public section

/-!
# Tverberg prescribability, the AP-conjectures, and subcomplexes of `Δ_N`

Definitions for the results of the paper beyond Theorem 1.3.

* `face σ`: the closed face of `Δ_N` spanned by a vertex set `σ`.
* `DisjFaces dd σ`: `r` pairwise disjoint (nonempty) faces with `dim σᵢ ≤ dᵢ`, i.e.
  `|σᵢ| ≤ dᵢ + 1`.
* `ImagesMeet f σ`: `f(σ₁) ∩ ⋯ ∩ f(σ_r) ≠ ∅`.
* `TopPrescribableAt r d N dd` and `TopPrescribable r d dd`: continuous Tverberg prescribability
  [paper, §1]. `AffPrescribableAt` and `AffPrescribable` are the affine versions, where an affine
  map `Δ_N → ℝ^d` is determined by the images `p v` of the vertices.
* `Admissible r d dd`: inequalities (1) of [paper, §1].
* `Balanced dd`: `max |dᵢ - dⱼ| ≤ 1`.
* `TopAPConjecture` ([paper, Conj. 1.1]) and `AffAPConjecture` ([paper, Conj. 1.7]).
* `Cx N`: a simplicial complex on the vertex set of `Δ_N`; every finite complex is of this form.
  `PiK K e` and `SigmaK K e` are `Π_r(K)` and `Σ_r(K)` ([paper, Defs. 2.1, 2.2]).

Transfer lemmas: prescribability for a tuple implies it for any tuple obtained by reindexing along
an injection and enlarging entries (`TopPrescribableAt.of_embedding`). This covers both
permutations and dropping faces.
-/

noncomputable section

open Finset

namespace AdmissiblePrescribable

variable {r : ℕ}

/-! ### Faces, disjoint faces, and prescribability -/

/-- The closed face `σ̄ ⊆ Δ_N` spanned by a set `σ` of vertices. -/
def face {N : ℕ} (σ : Finset (Fin (N + 1))) : Set (Fin (N + 1) → ℝ) :=
  {x | x ∈ Simplex N ∧ supp x ⊆ σ}

/-- `σ₁, …, σ_r` are pairwise disjoint nonempty faces of `Δ_N` with `dim σᵢ ≤ dᵢ`. -/
def DisjFaces {N : ℕ} (dd : Fin r → ℕ) (σ : Fin r → Finset (Fin (N + 1))) : Prop :=
  (∀ i, (σ i).Nonempty ∧ #(σ i) ≤ dd i + 1) ∧ ∀ i j, i ≠ j → Disjoint (σ i) (σ j)

/-- `f(σ₁) ∩ ⋯ ∩ f(σ_r) ≠ ∅`. -/
def ImagesMeet {N d : ℕ} (f : (Fin (N + 1) → ℝ) → Fin d → ℝ) (σ : Fin r → Finset (Fin (N + 1))) :
    Prop :=
  ∃ y, ∀ i, y ∈ f '' face (σ i)

/-- Every continuous map `Δ_N → ℝ^d` maps `r` pairwise disjoint faces of dimensions `≤ dᵢ` to
sets with a common point. -/
def TopPrescribableAt (r d N : ℕ) (dd : Fin r → ℕ) : Prop :=
  ∀ f : (Fin (N + 1) → ℝ) → Fin d → ℝ, ContinuousOn f (Simplex N) →
    ∃ σ : Fin r → Finset (Fin (N + 1)), DisjFaces dd σ ∧ ImagesMeet f σ

/-- `(d₁, …, d_r)` is *continuous Tverberg prescribable* for `r` and `d` [paper, §1]. -/
def TopPrescribable (r d : ℕ) (dd : Fin r → ℕ) : Prop :=
  ∃ N, TopPrescribableAt r d N dd

/-- The affine map `Δ_N → ℝ^d` with vertex images `p v`. -/
def affMap {N d : ℕ} (p : Fin (N + 1) → Fin d → ℝ) (x : Fin (N + 1) → ℝ) : Fin d → ℝ :=
  ∑ v, x v • p v

/-- Every affine map `Δ_N → ℝ^d` maps `r` pairwise disjoint faces of dimensions `≤ dᵢ` to sets
with a common point. -/
def AffPrescribableAt (r d N : ℕ) (dd : Fin r → ℕ) : Prop :=
  ∀ p : Fin (N + 1) → Fin d → ℝ, ∃ σ : Fin r → Finset (Fin (N + 1)),
    DisjFaces dd σ ∧ ImagesMeet (affMap p) σ

/-- `(d₁, …, d_r)` is *affine Tverberg prescribable* for `r` and `d` [paper, §1]. -/
def AffPrescribable (r d : ℕ) (dd : Fin r → ℕ) : Prop :=
  ∃ N, AffPrescribableAt r d N dd

/-- The *admissibility* inequalities (1) of [paper, §1]:
`d₁ + ⋯ + d_r ≥ (r - 1)d` and `⌊d/2⌋ ≤ d₁ ≤ ⋯ ≤ d_r ≤ d`. -/
def Admissible (r d : ℕ) (dd : Fin r → ℕ) : Prop :=
  Monotone dd ∧ (∀ i, d / 2 ≤ dd i ∧ dd i ≤ d) ∧ (r - 1) * d ≤ ∑ i, dd i

/-- A tuple is *balanced* if any two entries differ by at most one. -/
def Balanced (dd : Fin r → ℕ) : Prop :=
  ∀ i j, dd i ≤ dd j + 1

/-- **Conjecture 1.1** (topological AP-conjecture, [Blagojević–Frick–Ziegler, Conj. 6.9]):
every admissible tuple is continuous Tverberg prescribable. -/
def TopAPConjecture : Prop :=
  ∀ (r d : ℕ) (dd : Fin r → ℕ), 1 ≤ r → 1 ≤ d → Admissible r d dd → TopPrescribable r d dd

/-- **Conjecture 1.7** (affine AP-conjecture): every admissible tuple is affine Tverberg
prescribable. -/
def AffAPConjecture : Prop :=
  ∀ (r d : ℕ) (dd : Fin r → ℕ), 1 ≤ r → 1 ≤ d → Admissible r d dd → AffPrescribable r d dd

/-! ### Basic facts -/

theorem supp_nonempty_of_mem_Simplex {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : x ∈ Simplex N) :
    (supp x).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro h
  have h0 : ∀ v, x v = 0 := fun v => notMem_supp.1 (by rw [h]; exact Finset.notMem_empty v)
  have := hx.2
  simp [h0] at this

theorem mem_face_supp {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : x ∈ Simplex N) : x ∈ face (supp x) :=
  ⟨hx, subset_rfl⟩

theorem face_subset_Simplex {N : ℕ} (σ : Finset (Fin (N + 1))) : face σ ⊆ Simplex N :=
  fun _ hx => hx.1

/-- `r` pairwise disjoint nonempty faces of `Δ_N` need `r ≤ N + 1` vertices. -/
theorem DisjFaces.le_card {N : ℕ} {dd : Fin r → ℕ} {σ : Fin r → Finset (Fin (N + 1))}
    (h : DisjFaces dd σ) : r ≤ N + 1 := by
  classical
  have hcard : #(univ.biUnion σ) = ∑ i, #(σ i) :=
    card_biUnion fun i _ j _ hij => h.2 i j hij
  have h1 : r ≤ ∑ i, #(σ i) := by
    calc r = ∑ _i : Fin r, 1 := by simp
      _ ≤ ∑ i, #(σ i) := sum_le_sum fun i _ => (h.1 i).1.card_pos
  have h2 : #(univ.biUnion σ) ≤ N + 1 := by simpa using card_le_univ (univ.biUnion σ)
  omega

/-- Sanity check on the definition (it is not vacuously true): prescribability at `N` fails
whenever `N + 1 < r`, since `Δ_N` has no `r` pairwise disjoint nonempty faces. -/
theorem not_topPrescribableAt_of_lt {d N : ℕ} {dd : Fin r → ℕ} (h : N + 1 < r) :
    ¬ TopPrescribableAt r d N dd := fun hp => by
  obtain ⟨σ, hσ, -⟩ := hp 0 continuousOn_const
  have := hσ.le_card
  omega

/-- Prescribability transfers along an injection `e : Fin r ↪ Fin q` of tuples with
`dd' (e i) ≤ dd i`: keep the faces indexed by the image of `e`. -/
theorem DisjFaces.comp_embedding {q N : ℕ} {dd : Fin r → ℕ} {dd' : Fin q → ℕ} (e : Fin r ↪ Fin q)
    (hdd : ∀ i, dd' (e i) ≤ dd i) {σ : Fin q → Finset (Fin (N + 1))} (h : DisjFaces dd' σ) :
    DisjFaces dd (σ ∘ e) :=
  ⟨fun i => ⟨(h.1 (e i)).1, (h.1 (e i)).2.trans (by have := hdd i; omega)⟩,
    fun i j hij => h.2 (e i) (e j) (e.injective.ne hij)⟩

theorem ImagesMeet.comp_embedding {q N d : ℕ} (e : Fin r ↪ Fin q)
    {f : (Fin (N + 1) → ℝ) → Fin d → ℝ} {σ : Fin q → Finset (Fin (N + 1))}
    (h : ImagesMeet f σ) : ImagesMeet f (σ ∘ e) := by
  obtain ⟨y, hy⟩ := h
  exact ⟨y, fun i => hy (e i)⟩

theorem TopPrescribableAt.of_embedding {q d N : ℕ} {dd : Fin r → ℕ} {dd' : Fin q → ℕ}
    (e : Fin r ↪ Fin q) (hdd : ∀ i, dd' (e i) ≤ dd i) (h : TopPrescribableAt q d N dd') :
    TopPrescribableAt r d N dd := by
  intro f hf
  obtain ⟨σ, hσ, hm⟩ := h f hf
  exact ⟨σ ∘ e, hσ.comp_embedding e hdd, hm.comp_embedding e⟩

theorem TopPrescribable.of_embedding {q d : ℕ} {dd : Fin r → ℕ} {dd' : Fin q → ℕ}
    (e : Fin r ↪ Fin q) (hdd : ∀ i, dd' (e i) ≤ dd i) (h : TopPrescribable q d dd') :
    TopPrescribable r d dd := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N, hN.of_embedding e hdd⟩

theorem AffPrescribableAt.of_embedding {q d N : ℕ} {dd : Fin r → ℕ} {dd' : Fin q → ℕ}
    (e : Fin r ↪ Fin q) (hdd : ∀ i, dd' (e i) ≤ dd i) (h : AffPrescribableAt q d N dd') :
    AffPrescribableAt r d N dd := by
  intro p
  obtain ⟨σ, hσ, hm⟩ := h p
  exact ⟨σ ∘ e, hσ.comp_embedding e hdd, hm.comp_embedding e⟩

/-- Prescribability is invariant under permuting the tuple. -/
theorem TopPrescribableAt.of_perm {d N : ℕ} {dd : Fin r → ℕ} (π : Equiv.Perm (Fin r))
    (h : TopPrescribableAt r d N (dd ∘ π)) : TopPrescribableAt r d N dd :=
  h.of_embedding π.symm.toEmbedding fun i => by simp

/-! ### Balanced tuples -/

theorem k1_comp_perm (dd : Fin r → ℕ) (π : Equiv.Perm (Fin r)) : k1 (dd ∘ π) = k1 dd :=
  π.surjective.iInf_comp dd

theorem dhat_comp_perm (dd : Fin r → ℕ) (π : Equiv.Perm (Fin r)) (i : Fin r) :
    dhat (dd ∘ π) i = dhat dd (π i) := by
  simp only [dhat, k1_comp_perm, Function.comp_apply]

theorem sum_dhat_comp_perm (dd : Fin r → ℕ) (π : Equiv.Perm (Fin r)) :
    ∑ i, dhat (dd ∘ π) i = ∑ i, dhat dd i := by
  simp only [dhat_comp_perm]
  exact Equiv.sum_comp π (dhat dd)

/-- An unbalanced tuple has `∑ d̂ᵢ < ∑ dᵢ`. -/
theorem sum_dhat_lt_of_not_balanced {dd : Fin r → ℕ} (h : ¬ Balanced dd) :
    ∑ i, dhat dd i < ∑ i, dd i := by
  simp only [Balanced] at h
  push Not at h
  obtain ⟨i, j, hij⟩ := h
  refine Finset.sum_lt_sum (fun k _ => dhat_le dd k) ⟨i, Finset.mem_univ _, ?_⟩
  have h1 := dhat_le_succ_k1 dd i
  have h2 := k1_le dd j
  omega

/-- The balanced replacement of a balanced tuple is the tuple itself. -/
theorem dhat_eq_self_of_balanced {dd : Fin r → ℕ} (h : Balanced dd) (i : Fin r) :
    dhat dd i = dd i := by
  obtain ⟨j, hj⟩ := exists_eq_k1 (Fin.pos i) dd
  have := h i j
  simp only [dhat]
  omega

/-! ### Simplicial complexes on the vertices of `Δ_N` -/

/-- A simplicial complex on the vertex set `Fin (N + 1)` of `Δ_N`: a family of nonempty faces
closed under taking nonempty subsets. -/
structure Cx (N : ℕ) where
  /-- The faces, as vertex sets. -/
  faces : Set (Finset (Fin (N + 1)))
  nonempty_of_mem : ∀ σ ∈ faces, σ.Nonempty
  down_closed : ∀ σ ∈ faces, ∀ τ ⊆ σ, τ.Nonempty → τ ∈ faces

/-- The full simplex `Δ_N` as a complex. -/
def Cx.full (N : ℕ) : Cx N where
  faces := {σ | σ.Nonempty}
  nonempty_of_mem _ h := h
  down_closed _ _ _ _ h := h

/-- The geometric realization `|K| ⊆ Δ_N`. -/
def Cx.space {N : ℕ} (K : Cx N) : Set (Fin (N + 1) → ℝ) :=
  Realization K.faces

/-- `Π_r^e(K)` ([paper, Def. 2.1]): tuples in `Π_r^e(Δ_N)` whose supports are faces of `K`. -/
def PiK {N : ℕ} (K : Cx N) (e : Fin r → ℕ) : Set (Fin r → Fin (N + 1) → ℝ) :=
  {x | x ∈ PiSet r N e ∧ ∀ i, supp (x i) ∈ K.faces}

/-- `Σ_r^e(K)` ([paper, Def. 2.2]): points of `Σ_r^e(Δ_N)` whose nonzero parts are supported on
faces of `K`. -/
def SigmaK {N : ℕ} (K : Cx N) (e : Fin r → ℕ) : Set (Fin r → Fin (N + 1) → ℝ) :=
  {z | z ∈ SigmaSet r N e ∧ ∀ i, (supp (z i)).Nonempty → supp (z i) ∈ K.faces}

theorem PiK_subset {N : ℕ} (K : Cx N) (e : Fin r → ℕ) : PiK K e ⊆ PiSet r N e :=
  fun _ hx => hx.1

theorem SigmaK_subset {N : ℕ} (K : Cx N) (e : Fin r → ℕ) : SigmaK K e ⊆ SigmaSet r N e :=
  fun _ hz => hz.1

theorem PiK_full {N : ℕ} (e : Fin r → ℕ) : PiK (Cx.full N) e = PiSet r N e := by
  ext x
  exact ⟨fun hx => hx.1, fun hx => ⟨hx, fun i => supp_nonempty_of_mem_Simplex (hx.1 i)⟩⟩

theorem SigmaK_full {N : ℕ} (e : Fin r → ℕ) : SigmaK (Cx.full N) e = SigmaSet r N e := by
  ext z
  exact ⟨fun hz => hz.1, fun hz => ⟨hz, fun _ h => h⟩⟩

theorem tupAct_mem_PiK {N : ℕ} {K : Cx N} {e : Fin r → ℕ} (π : Equiv.Perm (Fin r))
    {x : Fin r → Fin (N + 1) → ℝ} (hx : x ∈ PiK K e) : tupAct π x ∈ PiK K e :=
  ⟨tupAct_mem_PiSet π hx.1, fun _ => hx.2 _⟩

theorem tupAct_mem_SigmaK {N : ℕ} {K : Cx N} {e : Fin r → ℕ} (π : Equiv.Perm (Fin r))
    {z : Fin r → Fin (N + 1) → ℝ} (hz : z ∈ SigmaK K e) : tupAct π z ∈ SigmaK K e :=
  ⟨tupAct_mem_SigmaSet π hz.1, fun _ => hz.2 _⟩

theorem PiSet_mono {N : ℕ} {e e' : Fin r → ℕ} (h : e ≤ e') : PiSet r N e ⊆ PiSet r N e' :=
  fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.mono le_rfl h⟩

theorem SigmaSet_mono {N : ℕ} {e e' : Fin r → ℕ} (h : e ≤ e') :
    SigmaSet r N e ⊆ SigmaSet r N e' :=
  fun _ hz => ⟨hz.1, hz.2.mono le_rfl h⟩

end AdmissiblePrescribable

end
