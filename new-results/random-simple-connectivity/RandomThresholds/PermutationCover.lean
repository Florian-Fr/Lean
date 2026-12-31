import RandomThresholds.SpectralSection

open BigOperators Finset
noncomputable section

namespace RandomThresholds.PermutationCover
open SpectralSection

variable {V : Type*} {I : Type*}

/-- Edge transport on a finite base with an arbitrary sheet type.
    The triangle condition is needed only for triangles of positive weight. -/
structure Transport (t : V → V → V → ℝ) where
  perm : V → V → Equiv.Perm I
  inv : ∀ u v, perm v u = (perm u v).symm
  cocycle : ∀ u v z, t u v z ≠ 0 → ∀ i, perm v z (perm u v i) = perm u z i

variable (t : V → V → V → ℝ) (A : Transport (I := I) t)

/-- The actual lift of ordered triangular weights by edge transport. -/
def liftTriple [DecidableEq I] (x y z : V × I) : ℝ :=
  if y.2 = A.perm x.1 y.1 x.2 ∧ z.2 = A.perm x.1 z.1 x.2 then
    t x.1 y.1 z.1 else 0

/-- The actual lifted edge weight, zero on all nontransported pairs. -/
def liftEdge [Fintype V] [DecidableEq I] (x y : V × I) : ℝ :=
  if y.2 = A.perm x.1 y.1 x.2 then edgeWeight t x.1 y.1 else 0

theorem liftTriple_nonneg [DecidableEq I] (ht : ∀ u v z, 0 ≤ t u v z) :
    ∀ x y z, 0 ≤ liftTriple t A x y z := by
  intro x y z
  unfold liftTriple
  split
  · exact ht _ _ _
  · exact le_rfl

theorem transport_reverse (u v : V) (i j : I) :
    j = A.perm u v i ↔ i = A.perm v u j := by
  rw [A.inv u v]
  constructor
  · intro h; rw [h, Equiv.symm_apply_apply]
  · intro h; rw [h, Equiv.apply_symm_apply]

theorem liftTriple_swap [DecidableEq I] (hs : ∀ u v z, t u v z = t v u z) :
    ∀ x y z, liftTriple t A x y z = liftTriple t A y x z := by
  intro x y z
  unfold liftTriple
  by_cases ht : t x.1 y.1 z.1 = 0
  · rw [← hs x.1 y.1 z.1, ht]
    simp
  rw [← hs x.1 y.1 z.1]
  have hiff : (y.2 = A.perm x.1 y.1 x.2 ∧ z.2 = A.perm x.1 z.1 x.2) ↔
      (x.2 = A.perm y.1 x.1 y.2 ∧ z.2 = A.perm y.1 z.1 y.2) := by
    constructor
    · rintro ⟨hy,hz⟩
      exact ⟨(transport_reverse t A _ _ _ _).mp hy, by
        rw [hy, A.cocycle _ _ _ ht]; exact hz⟩
    · rintro ⟨hx,hz⟩
      have hy := (transport_reverse t A _ _ _ _).mpr hx
      exact ⟨hy, by rw [hy, A.cocycle _ _ _ ht] at hz; exact hz⟩
  simp only [hiff]

theorem liftTriple_tail_swap [DecidableEq I] (hs : ∀ u v z, t u v z = t u z v) :
    ∀ x y z, liftTriple t A x y z = liftTriple t A x z y := by
  intro x y z
  simp only [liftTriple, and_comm, hs]

section BaseLink

variable [Fintype V]

theorem centered_to_full_rayleigh (w : V → V → ℝ) (lam : ℝ)
    (hs : ∀ u v, w u v = w v u) (hm : mass w ≠ 0)
    (hl : ∀ f, weightedMeanNum w f = 0 → energy w f ≤ lam * weightedNormSq w f)
    (f : V → ℝ) : energy w f ≤ lam * weightedNormSq w f +
      (1-lam) * mass w * (weightedMeanNum w f / mass w)^2 := by
  let b := weightedMeanNum w f / mass w
  have hb : b * mass w = weightedMeanNum w f := by dsimp [b]; field_simp
  have hc : weightedMeanNum w (fun u => f u - b) = 0 := by
    rw [weightedMean_shift, hb, sub_self]
  have h := hl _ hc
  rw [energy_shift _ _ _ hs, weightedNormSq_shift] at h
  have h1 : 2*b*weightedMeanNum w f = 2*b^2*mass w := by
    rw [← hb]; ring
  rw [h1] at h
  change energy w f ≤ lam * weightedNormSq w f + (1-lam)*mass w*b^2
  nlinarith only [h]

theorem base_link_rayleigh (lam : ℝ)
    (hs : ∀ u v z, t u v z = t u z v)
    (hp : ∀ u, vertexWeight (edgeWeight t) u ≠ 0)
    (hl : ∀ u f, weightedMeanNum (t u) f = 0 →
      energy (t u) f ≤ lam * weightedNormSq (t u) f)
    (f : V → ℝ) (u : V) :
    (∑ v, ∑ z, t u v z * f v * f z) ≤
        lam * (∑ v, edgeWeight t u v * f v ^ 2) +
        (1 - lam) * vertexWeight (edgeWeight t) u * rowMean (edgeWeight t) f u ^ 2 := by
  exact centered_to_full_rayleigh (t u) lam (hs u) (hp u) (hl u) f

end BaseLink

section Finite
variable [Fintype V] [Fintype I] [DecidableEq I]

theorem liftEdge_eq [DecidableEq V] : edgeWeight (liftTriple t A) = liftEdge t A := by
  funext x y
  unfold edgeWeight liftTriple liftEdge
  rw [Fintype.sum_prod_type]
  by_cases h : y.2 = A.perm x.1 y.1 x.2
  · simp [h, edgeWeight]
  · simp [h]

theorem lift_vertexWeight [DecidableEq V] (x : V × I) :
    vertexWeight (edgeWeight (liftTriple t A)) x = vertexWeight (edgeWeight t) x.1 := by
  rw [liftEdge_eq]
  unfold vertexWeight liftEdge
  simp [Fintype.sum_prod_type]

/-- A function on the lifted graph restricted to the neighbors of a chosen
    lift, using the canonical local identification of each lifted link. -/
def pullLink (x : V × I) (f : V × I → ℝ) (v : V) : ℝ :=
  f (v, A.perm x.1 v x.2)

theorem lift_rowMean [DecidableEq V] (x : V × I) (f : V × I → ℝ) :
    rowMean (edgeWeight (liftTriple t A)) f x = rowMean (edgeWeight t) (pullLink t A x f) x.1 := by
  unfold rowMean
  rw [lift_vertexWeight, liftEdge_eq]
  simp [Fintype.sum_prod_type, liftEdge, pullLink, ite_mul]

theorem lift_link_norm [DecidableEq V] (x : V × I) (f : V × I → ℝ) :
    (∑ y, edgeWeight (liftTriple t A) x y * f y ^ 2) =
      ∑ v, edgeWeight t x.1 v * pullLink t A x f v ^ 2 := by
  rw [liftEdge_eq]
  simp [Fintype.sum_prod_type, liftEdge, pullLink, ite_mul]

theorem lift_link_energy (x : V × I) (f : V × I → ℝ) :
    (∑ y, ∑ z, liftTriple t A x y z * f y * f z) =
      ∑ v, ∑ u, t x.1 v u * pullLink t A x f v * pullLink t A x f u := by
  simp [Fintype.sum_prod_type, liftTriple, pullLink, ite_mul, ite_and]


theorem lift_link_rayleigh [DecidableEq V] (lam : ℝ)
    (hl : ∀ (f : V → ℝ) u,
      (∑ v, ∑ z, t u v z * f v * f z) ≤
        lam * (∑ v, edgeWeight t u v * f v ^ 2) +
        (1 - lam) * vertexWeight (edgeWeight t) u * rowMean (edgeWeight t) f u ^ 2)
    (f : V × I → ℝ) (x : V × I) :
    (∑ v, ∑ z, liftTriple t A x v z * f v * f z) ≤
        lam * (∑ v, edgeWeight (liftTriple t A) x v * f v ^ 2) +
        (1 - lam) * vertexWeight (edgeWeight (liftTriple t A)) x *
          rowMean (edgeWeight (liftTriple t A)) f x ^ 2 := by
  rw [lift_link_energy, lift_link_norm, lift_vertexWeight, lift_rowMean]
  exact hl (pullLink t A x f) x.1

end Finite

/-- The section inequality for an actual finite cover encoded by edge
    permutations and triangular cocycle relations.  The hypothesized local
    Rayleigh bounds are those of the *base* graph links. -/
theorem finite_transport_section [Fintype V] {Q : ℕ}
    (t : V → V → V → ℝ) (A : Transport (I := Fin Q) t)
    (s : V → Fin Q) (lam : ℝ)
    (hq : 0 < Q)
    (hp : ∀ u, 0 < vertexWeight (edgeWeight t) u)
    (ht : ∀ u v z, 0 ≤ t u v z)
    (hs : ∀ u v z, t u v z = t v u z)
    (hc : ∀ u v z, t u v z = t u z v)
    (hconn : PositiveConnected (edgeWeight (liftTriple t A)))
    (hlam : 0 ≤ lam) (hlam' : lam < (1/2 : ℝ))
    (hl : ∀ u f, weightedMeanNum (t u) f = 0 →
      energy (t u) f ≤ lam * weightedNormSq (t u) f) :
    (∑ u, ∑ v, liftEdge t A (u,s u) (v,s v)) ≤
      (lam / (1 - lam) + (1 - lam / (1 - lam)) / (Q : ℝ)) * mass (edgeWeight t) := by
  classical
  have hcyc : ∀ u v z, liftTriple t A u v z = liftTriple t A v z u := by
    intro u v z
    rw [liftTriple_swap t A hs u v z, liftTriple_tail_swap t A hc v u z]
  rw [← liftEdge_eq]
  exact section_bound_from_links (liftTriple t A) (vertexWeight (edgeWeight t)) s lam hq
    (fun x => by rw [lift_vertexWeight]; exact hp x.1)
    (liftTriple_nonneg t A ht) (liftTriple_swap t A hs) hcyc hconn
    (fun u i => lift_vertexWeight t A (u,i)) hlam hlam'
    (lift_link_rayleigh t A lam (base_link_rayleigh t lam hc (fun u => (hp u).ne') hl))

end RandomThresholds.PermutationCover
