module

public import FewVertices.Defs
public import Mathlib.Combinatorics.SetFamily.KruskalKatona

@[expose] public section

/-! # Uniform layers of a simplicial complex and its non-faces -/

noncomputable section
namespace FewVertices
open TopComb Finset
open scoped Classical

/-- The number of faces with exactly `k` vertices. -/
def faceCount {N : ℕ} (K : Cx N) (k : ℕ) : ℕ :=
  ((univ.powersetCard k).filter (· ∈ K.faces)).card

/-- A complex in the nonempty-face convention has no zero-element face. -/
@[simp] theorem faceCount_zero {N : ℕ} (K : Cx N) : faceCount K 0 = 0 := by
  have h : ∅ ∉ K.faces := fun hs => not_nonempty_empty (K.nonempty_of_mem ∅ hs)
  simp [faceCount,h]

theorem choose_ambient_split {d k : ℕ} (hk : 1 ≤ k) :
    (d+3).choose k = (d+2).choose k + (d+2).choose (k-1) := by
  cases k with
  | zero => omega
  | succ k => rw [Nat.choose_succ_succ, Nat.succ_sub_one, Nat.add_comm]

/-- Few faces force two disjoint non-faces. The non-faces in the uniform layer
may contain smaller non-faces. -/
theorem nonfaces_not_intersecting_of_uniform_bound {d k : ℕ} (K : Cx (d+2)) (hk : 1 ≤ k)
    (hfew : faceCount K k < (d+2).choose k)
    (uniformBound : ∀ F : Finset (Finset (Fin (d+3))),
      (F : Set (Finset (Fin (d+3)))).Intersecting → (F : Set (Finset (Fin (d+3)))).Sized k →
        F.card ≤ (d+2).choose (k-1)) : ¬ (nonfaces K).Intersecting := by
  let U := (univ : Finset (Fin (d+3))).powersetCard k
  let M := U.filter (fun A => A ∉ K.faces)
  have sized : (M : Set (Finset (Fin (d+3)))).Sized k :=
    fun _ h => (mem_powersetCard.mp (mem_filter.mp h).1).2
  have inc : (M : Set (Finset (Fin (d+3)))) ⊆ nonfaces K := fun A h =>
    ⟨card_pos.mp (by rw [sized h]; omega), (mem_filter.mp h).2⟩
  intro intersect
  have bound := uniformBound M (Set.Intersecting.mono inc intersect) sized
  have total : faceCount K k + M.card = (d+3).choose k := calc
    _ = U.card := U.card_filter_add_card_filter_not (· ∈ K.faces)
    _ = _ := by simp [U]
  rw [choose_ambient_split hk] at total
  omega

/-- The Erdős–Ko–Rado theorem bounds the missing k-faces of a complex
whose family of non-faces is intersecting. -/
theorem nonfaces_not_intersecting_of_few {d k : ℕ} (K : Cx (d+2)) (hk : 1 ≤ k)
    (hr : k ≤ (d+3)/2) (hfew : faceCount K k < (d+2).choose k) : ¬ (nonfaces K).Intersecting := by
  apply nonfaces_not_intersecting_of_uniform_bound K hk hfew
  intro F hi hu
  simpa only [show d+3-1=d+2 by omega] using erdos_ko_rado hi hu hr

/-- Within a positive uniform layer, forbidding a family deletes exactly its members. -/
theorem mem_sigmaF_uniform {N k : ℕ} {F : Set (Finset (Fin (N+1)))} (hF : F.Sized k)
    (hk : 0 < k) {s : Finset (Fin (N+1))} (hs : s.card = k) :
    s ∈ (sigmaF F).faces ↔ s ∉ F := by
  constructor
  · exact fun h ht => h.2 s ht (Subset.refl s)
  · intro h
    refine ⟨card_pos.mp (hs.symm ▸ hk),fun t ht hsub => ?_⟩
    exact h ((eq_of_subset_of_card_le hsub (by rw [hs,hF ht])) ▸ ht)

/-- The forbidden members and the remaining faces partition the entire uniform layer. -/
theorem faceCount_add_card_uniform {N k : ℕ} (F : Finset (Finset (Fin (N+1))))
    (hF : (F : Set (Finset (Fin (N+1)))).Sized k) (hk : 0 < k) :
    faceCount (sigmaF (F : Set (Finset (Fin (N+1))))) k + F.card = (N+1).choose k := by
  let U := (univ : Finset (Fin (N+1))).powersetCard k
  have eq : U.filter (fun A => A ∉ (sigmaF (F : Set (Finset (Fin (N+1))))).faces) = F := by
    ext A
    constructor
    · intro h
      obtain ⟨ha,hb⟩ := mem_filter.mp h
      have hc := (mem_powersetCard.mp ha).2
      exact not_not.mp (fun h => hb ((mem_sigmaF_uniform hF hk hc).2 h))
    · intro ha
      have hc := hF ha
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hc⟩,
        fun h => (mem_sigmaF_uniform hF hk hc).1 h ha⟩
  have total := U.card_filter_add_card_filter_not (· ∈ (sigmaF (F : Set (Finset (Fin (N+1))))).faces)
  rw [eq] at total
  exact total.trans (by simp [U])

/-- The uniform star of a vertex, viewed as forbidden sets. -/
def forbiddenStar {n : ℕ} (v : Fin n) (k : ℕ) : Set (Finset (Fin n)) :=
  {A | A.card = k ∧ v ∈ A}

theorem forbiddenStar_intersecting {n : ℕ} (v : Fin n) (k : ℕ) :
    (forbiddenStar v k).Intersecting :=
  fun _ hA _ hB hdisj => Finset.disjoint_left.mp hdisj hA.2 hB.2

/-- At the threshold the surviving k-faces are exactly the k-subsets avoiding the star vertex. -/
theorem faceCount_forbiddenStar {N k : ℕ} (v : Fin (N+1)) (hk : 0 < k) :
    faceCount (sigmaF (forbiddenStar v k)) k = N.choose k := by
  have sized : (forbiddenStar v k).Sized k := fun _ h => h.1
  have eq : ((univ.powersetCard k).filter (· ∈ (sigmaF (forbiddenStar v k)).faces)) =
      (univ.erase v).powersetCard k := by
    ext A
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, subset_erase]
    constructor
    · rintro ⟨hc,ha⟩
      exact ⟨fun hv => (mem_sigmaF_uniform sized hk hc).1 ha ⟨hc,hv⟩,hc⟩
    · rintro ⟨hv,hc⟩
      exact ⟨hc,(mem_sigmaF_uniform sized hk hc).2 (fun h => hv h.2)⟩
  rw [faceCount,eq,card_powersetCard,card_erase_of_mem (mem_univ v)]
  simp

/-- For k at least two, every ambient vertex occurs in the sharp example. -/
theorem singleton_mem_sigmaF_forbiddenStar {N k : ℕ} (v w : Fin (N+1)) (hk : 2 ≤ k) :
    {w} ∈ (sigmaF (forbiddenStar v k)).faces := by
  refine ⟨singleton_nonempty _,fun t ht hsub => ?_⟩
  have hc := card_le_card hsub
  rw [card_singleton,ht.1] at hc
  omega

/-- In the convention that counts the empty face, absence of that face means
the complex is void. Its realization embeds in every sphere. -/
theorem void_embedsInSphere {N : ℕ} (K : Cx N) (h : K.faces = ∅) (D : ℕ) :
    EmbedsInSphere K D := by
  apply (EmbedsGeodesically.of_space_empty _ D).embedsInSphere
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hs := hx.2.2
  rw [h] at hs
  exact hs

/-- The paper's converse reasoning as a logical implication: the topological
characterization and the sparse-complex embedding criterion imply the classical
uniform-family bound. This argument uses only counting in the uniform layer. -/
theorem uniform_bound_of_embedding_criterion {d k : ℕ} (hk : 1 ≤ k)
    (obstruction : ∀ F : Set (Finset (Fin (d+3))), EmbedsInSphere (sigmaF F) d → ¬ F.Intersecting)
    (sparse : ∀ K : Cx (d+2), faceCount K k < (d+2).choose k → EmbedsInSphere K d)
    (F : Finset (Finset (Fin (d+3)))) (hi : (F : Set (Finset (Fin (d+3)))).Intersecting) (hu : (F : Set (Finset (Fin (d+3)))).Sized k) :
    F.card ≤ (d+2).choose (k-1) := by
  by_contra! large
  have total := faceCount_add_card_uniform F hu hk
  rw [choose_ambient_split hk] at total
  exact obstruction F (sparse (sigmaF (F : Set (Finset (Fin (d+3))))) (by omega)) hi

end FewVertices
