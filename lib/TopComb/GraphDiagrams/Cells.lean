module

public import TopComb.GraphConfiguration.Realization
public import TauCeti.Topology.CWComplex.Classical.FiniteCWType

/-!
# The finite CW structure on a multigraph

The characteristic maps are the constant maps to the vertices and the
parametrizations of the edges, rescaled from `[-1,1]` to `[0,1]`.
The attachment allows loops and parallel edges.
-/

@[expose] public section

noncomputable section

open Set Topology Metric TauCeti TopComb.Multigraph

universe u

namespace TopComb.GraphDiagrams

variable {V E : Type u} (Γ : Multigraph V E)

private theorem norm_one (x : Fin 1 → ℝ) : ‖x‖ = |x 0| := by
  simp [Pi.norm_def, Finset.univ_unique, show (default : Fin 1) = 0 from rfl]

private theorem coord_mem_unit {x : Fin 1 → ℝ} (h : x ∈ ball 0 1) :
    (x 0 + 1) / 2 ∈ Ioo (0 : ℝ) 1 := by
  rw [mem_ball, dist_zero_right, norm_one, abs_lt] at h
  constructor <;> linarith

private def zeroCell (v : V) : PartialEquiv (Fin 0 → ℝ) Γ.Realization where
  toFun _ := vertex v
  invFun _ := 0
  source := ball 0 1
  target := {vertex v}
  map_source' _ _ := rfl
  map_target' _ _ := by simp
  left_inv' _ _ := Subsingleton.elim _ _
  right_inv' _ h := (mem_singleton_iff.mp h).symm

private def oneCell (e : E) : PartialEquiv (Fin 1 → ℝ) Γ.Realization where
  toFun x := Γ.char e ((x 0 + 1) / 2)
  invFun y _ := 2 * coord e y - 1
  source := ball 0 1
  target := Γ.openEdge e
  map_source' _ h := char_mem_openEdge (coord_mem_unit h)
  map_target' y h := by
    obtain ⟨h₀,h₁⟩ := coord_mem h
    rw [mem_ball, dist_zero_right, norm_one, abs_lt]
    constructor <;> linarith
  left_inv' x h := by
    funext i
    have : i = 0 := Subsingleton.elim _ _
    rw [this, coord_char (coord_mem_unit h)]
    ring
  right_inv' y h := by
    rw [show (2 * coord e y - 1 + 1) / 2 = coord e y by ring]
    exact char_coord h

private def cells (V E : Type u) : ℕ → Type u
  | 0 => V
  | 1 => E
  | _+2 => PEmpty

private def cellMap : (n : ℕ) → cells V E n → PartialEquiv (Fin n → ℝ) Γ.Realization
  | 0 => zeroCell Γ
  | 1 => oneCell Γ
  | _+2 => fun i => nomatch i

private theorem zeromem (v : V) : vertex v ∈ cellMap Γ 0 v '' closedBall 0 1 :=
  ⟨0, by simp, rfl⟩

private theorem oneImage (e : E) {x : Fin 1 → ℝ} (hx : x ∈ ball 0 1) :
    cellMap Γ 1 e x ∈ Γ.openEdge e := char_mem_openEdge (coord_mem_unit hx)

private theorem disjointCells :
    (univ : Set (Σ n, cells V E n)).PairwiseDisjoint
      (fun ni => cellMap Γ ni.1 ni.2 '' ball 0 1) := by
  rintro ⟨m,i⟩ _ ⟨n,j⟩ _ hne
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,h⟩
  change cellMap Γ n j y = cellMap Γ m i x at h
  rcases m with _ | _ | m <;> rcases n with _ | _ | n
  · exact hne (congrArg (Sigma.mk 0) (vertex_injective h.symm))
  · exact vertex_notMem_openEdge i j (h ▸ oneImage Γ j hy)
  · exact nomatch j
  · exact vertex_notMem_openEdge j i (h.symm ▸ oneImage Γ i hx)
  · exact hne (congrArg (Sigma.mk 1)
      (openEdge_disjoint (oneImage Γ i hx) (h ▸ oneImage Γ j hy)))
  · exact nomatch j
  all_goals exact nomatch i

private theorem attach (n : ℕ) (i : cells V E n) :
    MapsTo (cellMap Γ n i) (sphere 0 1)
      (⋃ (m < n) (j : cells V E m), cellMap Γ m j '' closedBall 0 1) := by
  rcases n with _ | _ | n
  · intro x hx
    have he : x = 0 := Subsingleton.elim _ _
    rw [mem_sphere, he, dist_self] at hx
    exact (zero_ne_one hx).elim
  · intro x hx
    rw [mem_sphere,dist_zero_right,norm_one] at hx
    simp only [mem_iUnion]
    refine ⟨0,by decide,?_⟩
    change E at i
    change ∃ j, Γ.char i ((x 0 + 1) / 2) ∈ _
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hx with h | h
    · rw [h, show ((1:ℝ)+1)/2=1 by norm_num, char_one]
      exact ⟨_,zeromem Γ _⟩
    · rw [h, show ((-1:ℝ)+1)/2=0 by norm_num, char_zero]
      exact ⟨_,zeromem Γ _⟩
  · exact nomatch i

private theorem cover : (⋃ (n : ℕ) (j : cells V E n), cellMap Γ n j '' closedBall 0 1) = univ := by
  apply eq_univ_of_forall
  intro x
  simp only [mem_iUnion]
  rcases eq_vertex_or_eq_char x with ⟨v,rfl⟩ | ⟨e,t,ht,rfl⟩
  · exact ⟨0,v,zeromem Γ v⟩
  refine ⟨1,e,fun _ => 2*t-1,?_,?_⟩
  · rw [mem_closedBall, dist_zero_right, norm_one, abs_le]
    constructor <;> linarith [ht.1,ht.2]
  · change Γ.char e ((2*t-1+1)/2) = _
    congr 1
    ring

/-- Every finite multigraph has finite CW type in its realization topology. -/
theorem finite_graph [Finite V] [Finite E] : FiniteCWType Γ.Realization := by
  have hs (n) (i : cells V E n) : (cellMap Γ n i).source = ball 0 1 := by
    rcases n with _ | _ | n
    · rfl
    · rfl
    · exact nomatch i
  have hc (n) (i : cells V E n) :
      ContinuousOn (cellMap Γ n i) (closedBall 0 1) := by
    rcases n with _ | _ | n
    · exact continuousOn_const
    · exact ((continuous_char _).comp
        (((continuous_apply (0 : Fin 1)).add continuous_const).div_const 2)).continuousOn
    · exact nomatch i
  have hi (n) (i : cells V E n) :
      ContinuousOn (cellMap Γ n i).symm (cellMap Γ n i).target := by
    rcases n with _ | _ | n
    · exact continuousOn_const
    · exact continuousOn_pi.mpr fun _ => (continuousOn_const.mul
        (continuousOn_coord _)).sub continuousOn_const
    · exact nomatch i
  have hf : ∀ᶠ n : ℕ in Filter.atTop, IsEmpty (cells V E n) := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact inferInstanceAs (IsEmpty PEmpty)
  have hfin (n) : Finite (cells V E n) := by
    rcases n with _ | _ | n <;> simp only [cells] <;> infer_instance
  let := CWComplex.mkFinite _ _ (cellMap Γ) hf hfin hs hc hi
    (disjointCells Γ) (attach Γ) (cover Γ)
  have := CWComplex.finite_mkFinite _ _ (cellMap Γ) hf hfin hs hc hi
    (disjointCells Γ) (attach Γ) (cover Γ)
  exact (Homeomorph.Set.univ _).symm.finiteCWType

end TopComb.GraphDiagrams
