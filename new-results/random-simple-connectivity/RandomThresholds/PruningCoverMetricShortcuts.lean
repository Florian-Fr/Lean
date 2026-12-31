import RandomThresholds.PruningRealizationUniversal

/-! Metric theorem on actual realized universal-cover terminal graph
with parallel inverse shortcut rounds; concrete finite coset size bound. -/
set_option linter.unusedSectionVars false
namespace RandomThresholds.Pruning

open TriComplex Monoid.CoprodI
universe u v
variable {I : Type u} {J : Type v} [LinearOrder I] [DecidableEq J]
variable (V E F : I → Type) (X : ∀ i, TriComplex (V i) (E i) (F i))
variable (a : ∀ i, V i) (p : ∀ i, (X i).RootPaths (a i))
variable (A : SimpleGraph I) (src dst : J → I) (P : GraphPorts V A src dst)

theorem graph_cover_shortcut_thin [∀ i, Finite (V i)]
    [∀ i, Finite (blockGroup V E F X a i)] (hA : A.IsTree) (K D : ℕ)
    (hK : ∀ i, Nat.card (blockGroup V E F X a i) * Nat.card (V i) ≤ K+1)
    (Gseq : ℕ → SimpleGraph (GAVertex (J := J) V E F X a))
    (hbase : Gseq 0 = (graphAssemblyCover V E F X a p A src dst P).dartGraph)
    (hconn : ∀ n, (Gseq n).Connected)
    (hmono : ∀ n, Gseq n ≤ Gseq (n+1))
    (hadd : ∀ n, ∀ ⦃u v⦄, (Gseq (n+1)).Adj u v → (Gseq n).Adj u v ∨
      ∃ z, (Gseq n).Adj u z ∧ (Gseq n).Adj z v)
    {x y z : GAVertex (J := J) V E F X a}
    (q : (Gseq D).Walk x y) (hq : q.length = (Gseq D).dist x y)
    (r : (Gseq D).Walk x z) (t : (Gseq D).Walk z y)
    {b : GAVertex (J := J) V E F X a} (hb : b ∈ q.support) :
    ∃ c, (c ∈ r.support ∨ c ∈ t.support) ∧ (Gseq D).dist b c ≤ 3*(K+D) := by
  obtain ⟨S,hS,_,hc⟩ := graph_cover_interval_coverage V E F X a p A src dst P hA K hK
  have hcov : CoversIntervals hS id id (Gseq 0) K := hbase ▸ hc
  have hn := coversIntervals_iterate hS id id Gseq hconn hmono hadd hcov D
  exact shortcut_thin_triangle hS id id (Gseq D) (hconn D) (fun _ => rfl) hn q hq r t hb

/-- In the actual universal cover of a tree of simply connected or
projective-plane-like vertex spaces, local groups have order at most
two and the lifted coset bound is 2M for blocks of at most M vertices.
The resulting graph-geodesic thinness is at most 3(2M + D). -/
theorem graph_cover_order_two_shortcut [∀ i, Finite (V i)]
    [∀ i, Finite (blockGroup V E F X a i)] (hA : A.IsTree) (M D : ℕ)
    (hV : ∀ i, Nat.card (V i) ≤ M)
    (hG : ∀ i, Nat.card (blockGroup V E F X a i) ≤ 2)
    (Gseq : ℕ → SimpleGraph (GAVertex (J := J) V E F X a))
    (hbase : Gseq 0 = (graphAssemblyCover V E F X a p A src dst P).dartGraph)
    (hconn : ∀ n, (Gseq n).Connected)
    (hmono : ∀ n, Gseq n ≤ Gseq (n+1))
    (hadd : ∀ n, ∀ ⦃u v⦄, (Gseq (n+1)).Adj u v → (Gseq n).Adj u v ∨
      ∃ z, (Gseq n).Adj u z ∧ (Gseq n).Adj z v)
    {x y z : GAVertex (J := J) V E F X a}
    (q : (Gseq D).Walk x y) (hq : q.length = (Gseq D).dist x y)
    (r : (Gseq D).Walk x z) (t : (Gseq D).Walk z y)
    {b : GAVertex (J := J) V E F X a} (hb : b ∈ q.support) :
    ∃ c, (c ∈ r.support ∨ c ∈ t.support) ∧ (Gseq D).dist b c ≤ 3*(2*M+D) :=
  graph_cover_shortcut_thin V E F X a p A src dst P hA (2*M) D
    (fun i => (Nat.mul_le_mul (hG i) (hV i)).trans (Nat.le_succ _))
    Gseq hbase hconn hmono hadd q hq r t hb

#print axioms graph_cover_shortcut_thin
#print axioms graph_cover_order_two_shortcut
end RandomThresholds.Pruning
