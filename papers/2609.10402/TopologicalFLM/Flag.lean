module

public import TopologicalFLM.Bounds

@[expose] public section

/-!
# A tuple proof of the flag estimate in Theorem 30

Use the reflexive adjacency relation R of a graph. Its involution s
preserves adjacency and no vertex is adjacent to its partner. A finite
set of distinct representatives spans an antipodal crosspolytope in
the flag complex if all distinct representatives are adjacent to each
other and to each other's partners. The theorem works on any source
with equivariant continuous probability coordinates supported on cliques.
-/

noncomputable section
open Finset
namespace TopologicalFLM.Flag
variable {V : Type*} [Fintype V]

structure Data (V : Type*) where
  R : V → V → Prop
  s : Equiv.Perm V
  ss : Function.Involutive s
  symm : ∀ x y, R x y → R y x
  swap : ∀ x y, R (s x) y ↔ R x (s y)
  noPair : ∀ x, ¬ R x (s x)

variable (G : Data V) {k : ℕ}

def RankLE (k : ℕ) := ∀ C : Finset V,
  (∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.R x y ∧ G.R x (G.s y)) → C.card ≤ k

def score (c : Fin k → V) (x : V) : ℝ := by
  classical
  exact if ∀ i, G.R (c i) x then 1 else 0

def mat (k : ℕ) : PairedMatrix (Fin k → V) V where
  B c x := score G c x - score G c (G.s x)
  s := G.s
  r := Equiv.arrowCongr (Equiv.refl _) G.s
  ss := G.ss
  rr := by intro c; funext i; exact G.ss _
  neg_col := by intro c x; rw [G.ss, neg_sub]
  neg_row := by
    intro c x
    have he (y : V) : score G (Equiv.arrowCongr (Equiv.refl _) G.s c) y = score G c (G.s y) := by
      change score G (fun i => G.s (c i)) y = _
      have H : (∀ i, G.R (G.s (c i)) y) ↔ (∀ i, G.R (c i) (G.s y)) :=
        forall_congr' (fun i => G.swap (c i) y)
      unfold score
      split_ifs with h₁ h₂ h₂
      · rfl
      · exact (h₂ (H.mp h₁)).elim
      · exact (h₁ (H.mpr h₂)).elim
      · rfl
    rw [he, he, G.ss, neg_sub]
  bound := by intro c x; unfold score; split_ifs <;> norm_num

/-- A single row equals one on the whole support of a clique. -/
theorem row_exists (hk : RankLE G k) (S : Set V) (hn : S.Nonempty)
    (hc : ∀ x ∈ S, ∀ y ∈ S, G.R x y) :
    ∃ c : Fin k → V, ∀ x ∈ S, (mat G k).B c x = 1 := by
  classical
  let good := fun C : Finset V => (∀ x ∈ C, x ∈ S) ∧
    ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.R x (G.s y)
  let F := Finset.univ.filter good
  have mem (C : Finset V) : C ∈ F ↔ good C := by simp [F]
  obtain ⟨z,hz⟩ := hn
  have hs : {z} ∈ F := (mem _).mpr (by simp [good, hz])
  obtain ⟨C,hC,hm⟩ := Finset.exists_max_image F (fun C => C.card) ⟨_,hs⟩
  have hpos : 0 < C.card := by simpa using hm _ hs
  obtain ⟨hsub,hcross⟩ := (mem _).mp hC
  have hcard := hk C (fun x hx y hy hn => ⟨hc _ (hsub _ hx) _ (hsub _ hy), hcross x hx y hy hn⟩)
  have block (x : V) (hx : x ∈ S) : ∃ y ∈ C, ¬ G.R y (G.s x) := by
    by_contra! h
    have hout : x ∉ C := fun hx' => G.noPair x (h x hx')
    have hplus : insert x C ∈ F := by
      apply (mem _).mpr
      constructor
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact hx
        · exact hsub a ha
      · intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with ha | ha <;> rcases Finset.mem_insert.mp hb with hb | hb
        · exact (hab (ha.trans hb.symm)).elim
        · subst a
          exact (G.swap x b).mp (G.symm _ _ (h b hb))
        · subst b
          exact h a ha
        · exact hcross _ ha _ hb hab
    simpa [Finset.card_insert_of_notMem hout] using hm _ hplus
  have : Nonempty ↥C := Finset.nonempty_coe_sort.mpr (card_pos.mp hpos)
  obtain ⟨e⟩ : Nonempty (↥C ↪ Fin k) := Function.Embedding.nonempty_of_card_le (by simpa using hcard)
  let c : Fin k → V := fun i => (Function.invFun e i).val
  refine ⟨c, fun x hx => ?_⟩
  have hp : ∀ i, G.R (c i) x := fun i => hc _ (hsub _ (Function.invFun e i).property) _ hx
  obtain ⟨y,hy,hy'⟩ := block x hx
  have hf : ¬ ∀ i, G.R (c i) (G.s x) := by
    intro h
    have he : c (e ⟨y,hy⟩) = y := congrArg Subtype.val (Function.leftInverse_invFun e.injective _)
    exact hy' (he ▸ h (e ⟨y,hy⟩))
  change score G c x - score G c (G.s x) = _
  simp [score, hp, hf]

variable {X : Type*} [TopologicalSpace X]

/-- Bound for any space admitting equivariant probability coordinates on cliques. -/
theorem flag_bound [Nontrivial V] (hk : 0 < k) (hr : RankLE G k)
    (τ : X → X) (p : C(X, V → ℝ)) (hp : ∀ x, p x ∈ simplex V)
    (he : ∀ x, p (τ x) = p x ∘ G.s)
    (hc : ∀ x i j, p x i ≠ 0 → p x j ≠ 0 → G.R i j) :
    index τ ≤ ↑(4 * (k : ℝ) * Real.log (Fintype.card V)^2 : ℝ) := by
  classical
  let A := mat G k
  have hmem (x : X) : p x ∈ A.region 1 := by
    have hs : {i | p x i ≠ 0}.Nonempty := by
      by_contra! h
      have hh (i : V) : p x i = 0 := by
        by_contra hn
        have : i ∈ {i | p x i ≠ 0} := hn
        rw [h] at this
        exact this
      simpa [hh] using (hp x).2
    obtain ⟨c,hc'⟩ := row_exists G hr _ hs (fun i hi j hj => hc x i j hi hj)
    refine ⟨hp x, c, ?_⟩
    have eq : row A.B (p x) c = ∑ i, p x i := by
      apply sum_congr rfl
      intro i _
      by_cases h : p x i = 0
      · simp [h]
      · rw [hc' i h, one_mul]
    rw [eq, (hp x).2]
  let f : C(X, A.region 1) := ⟨fun x => ⟨p x,hmem x⟩, p.continuous.subtype_mk _⟩
  have he' (x : X) : f (τ x) = A.swap 1 (f x) := Subtype.ext (he x)
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
  have h := (simplexEstimate inferInstance inferInstance A 1 zero_lt_one le_rfl).pullback f he'
  apply h.index_le
  unfold targetDim
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, one_pow, div_one]
  refine (Nat.floor_le (by positivity)).trans_eq ?_
  ring

/-- The barycentric realization of the clique complex with reflexive adjacency R. -/
def points : Set (V → ℝ) := {p | p ∈ simplex V ∧ ∀ i j, p i ≠ 0 → p j ≠ 0 → G.R i j}

def flip (p : points G) : points G := by
  refine ⟨p.val ∘ G.s, ⟨fun i => p.property.1.1 _, ?_⟩, ?_⟩
  · exact (Equiv.sum_comp G.s p.val).trans p.property.1.2
  · intro i j hi hj
    have h := (G.swap i (G.s j)).mp (p.property.2 _ _ hi hj)
    rw [G.ss] at h
    exact h

/-- The flag inequality with any bound on the number of pairs in an induced crosspolytope. -/
theorem realization_bound [Nontrivial V] (hk : 0 < k) (hr : RankLE G k) :
    index (flip G) ≤ ↑(4 * (k : ℝ) * Real.log (Fintype.card V)^2 : ℝ) :=
  flag_bound G hk hr (flip G) ⟨Subtype.val, continuous_subtype_val⟩
    (fun p => p.property.1) (fun _ => rfl) (fun p => p.property.2)

end TopologicalFLM.Flag

