import Mathlib

/-- The red graph gives the red edges of the coloring. Its complement gives the blue edges. -/
noncomputable def erdos1182TriangleRamsey {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {order : ℕ | ∀ red : SimpleGraph (Fin order),
    (⊤ : SimpleGraph (Fin 3)).IsContained red ∨ G.IsContained redᶜ}

/-- The triangle-versus-graph Ramsey number attains the connected-graph lower bound. -/
def erdos1182TriangleGood {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  erdos1182TriangleRamsey G = 2 * n - 1

/-- The greatest feasible edge budget for which every connected graph is triangle-good. -/
noncomputable def erdos1182AllGraphsThreshold (n : ℕ) : ℕ :=
  sSup {q : ℕ | q ≤ n.choose 2 ∧
    ∀ G : SimpleGraph (Fin n), G.Connected → G.edgeSet.ncard ≤ q → erdos1182TriangleGood G}

/-- The greatest edge count attained by a single connected triangle-good graph. -/
noncomputable def erdos1182ExistentialMaximum (n : ℕ) : ℕ :=
  sSup {q : ℕ | ∃ G : SimpleGraph (Fin n),
    G.Connected ∧ erdos1182TriangleGood G ∧ G.edgeSet.ncard = q}

/-- The least edge count attained by an edge-maximal connected triangle-good graph. -/
noncomputable def erdos1182MaximalGraphMinimum (n : ℕ) : ℕ :=
  sInf {q : ℕ | ∃ G : SimpleGraph (Fin n),
    G.Connected ∧ erdos1182TriangleGood G ∧ G.edgeSet.ncard = q ∧
    ∀ H : SimpleGraph (Fin n), G ≤ H → erdos1182TriangleGood H → H = G}

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    (erdos1182ExistentialMaximum n : ℝ) / (erdos1182MaximalGraphMinimum n : ℝ) ≤
      (erdos1182MaximalGraphMinimum n : ℝ) / (erdos1182AllGraphsThreshold n : ℝ)
