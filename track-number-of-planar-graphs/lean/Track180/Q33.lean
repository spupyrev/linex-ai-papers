import Q33.Restrict
import Q33.PhaseC.TriEuler
import Q33.PhaseC.Classes
import Q33.P3T.Merge

/-!
# Q33 results used for track layouts

This module collects the rotation system, triangulation, BFS tripod partition,
component tracks, owner triangles and order merging. The original BFS partition
does not supply the stronger contact condition of the 180-track argument.
-/
