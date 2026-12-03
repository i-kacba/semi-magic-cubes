import WholeSquareArrangementMovingCensusCore

/-! Generated rectangle schedules and integer menu certificates. -/

namespace OMA.SemiMagicCubes.WholeSquareArrangementMovingCensus

def schedules : List Schedule := [
  ⟨87,[0, 1, 2, 4, 6],[(3, 0, 1, 4), (5, 0, 2, 3), (7, 0, 1, 6), (8, 0, 2, 6)]⟩,
  ⟨94,[1, 2, 3, 4, 6],[(0, 1, 3, 4), (5, 0, 2, 3), (7, 0, 1, 6), (8, 0, 2, 6)]⟩,
  ⟨95,[1, 2, 3, 6, 0, 4],[(5, 0, 2, 3), (7, 0, 1, 6), (8, 0, 2, 6)]⟩,
  ⟨119,[0, 1, 2, 4, 5, 6],[(3, 0, 1, 4), (7, 0, 1, 6), (8, 0, 2, 6)]⟩,
  ⟨127,[0, 3, 1, 4, 2, 5, 6],[(7, 0, 1, 6), (8, 0, 2, 6)]⟩,
  ⟨238,[1, 3, 2, 6, 5, 7],[(0, 2, 3, 5), (4, 0, 1, 3), (8, 0, 2, 6)]⟩,
  ⟨239,[5, 7, 0, 2, 3, 1, 6],[(4, 0, 1, 3), (8, 0, 2, 6)]⟩,
  ⟨255,[0, 1, 3, 4, 2, 5, 6, 7],[(8, 0, 2, 6)]⟩,
]

def records : MenuBuckets := [
  [
    ⟨(.mixed 4, .mixed 2, .mixed 6),[(0, 0, 0, 1), (1, 0, 0, 0)],[]⟩,
    ⟨(.mixed 4, .mixed 14, .mixed 2),[(1, 0, 0, 0)],[.pure (0) (1)]⟩,
    ⟨(.mixed 12, .mixed 3, .mixed 3),[(0, 0, 1, -1), (1, -1, 0, 0)],[]⟩,
    ⟨(.mixed 14, .mixed 12, .mixed 14),[(1, 0, 0, 0), (0, 1, -1, 1)],[]⟩,
    ⟨(.pure (1) (0), .mixed 12, .mixed 2),[(0, 0, 1, -1)],[.pure (1) (0), .pure (1) (3)]⟩
  ],
  [
    ⟨(.mixed 6, .mixed 14, .mixed 7),[(1, -1, 1, -1)],[.pure (1) (1)]⟩,
    ⟨(.mixed 14, .mixed 2, .mixed 3),[(0, 0, 1, -2)],[.pure (1) (0), .pure (2) (3)]⟩,
    ⟨(.mixed 3, .mixed 3, .mixed 3),[(0, 0, 0, 1), (1, -1, 0, 0)],[]⟩,
    ⟨(.mixed 7, .mixed 4, .mixed 4),[(0, 0, 0, 1), (2, -1, 0, 0)],[]⟩,
    ⟨(.mixed 7, .mixed 6, .mixed 14),[(1, -1, 1, -1)],[.pure (1) (1)]⟩
  ],
  [
    ⟨(.mixed 12, .mixed 2, .mixed 12),[(1, 0, 0, 0), (0, 0, 1, -1)],[]⟩,
    ⟨(.mixed 6, .mixed 6, .mixed 6),[(0, 0, 0, 1), (1, 0, 0, 0)],[]⟩,
    ⟨(.mixed 14, .mixed 7, .mixed 3),[(1, -1, 1, -1)],[.pure (1) (1)]⟩,
    ⟨(.pure (1) (1), .mixed 3, .mixed 14),[(1, -1, 1, -1)],[.pure (1) (1)]⟩
  ],
  [
    ⟨(.pure (0) (1), .mixed 7, .mixed 4),[(2, -1, 0, 0)],[.pure (0) (1), .pure (3) (2)]⟩,
    ⟨(.mixed 12, .mixed 7, .mixed 12),[(1, 0, -1, 1)],[]⟩,
    ⟨(.mixed 14, .mixed 12, .mixed 3),[(1, -1, 1, -1)],[.pure (1) (1)]⟩,
    ⟨(.mixed 3, .mixed 2, .mixed 12),[(0, 0, 1, -1)],[.pure (1) (0), .pure (1) (3)]⟩,
    ⟨(.mixed 7, .mixed 14, .mixed 4),[(2, -1, 0, 1)],[.pure (1) (-2), .pure (1) (1)]⟩
  ],
  [
    ⟨(.mixed 12, .mixed 12, .mixed 12),[(1, 0, 0, 0), (0, 0, 1, -1)],[]⟩,
    ⟨(.mixed 2, .mixed 4, .mixed 14),[(1, 0, 0, 0)],[.pure (0) (1)]⟩,
    ⟨(.mixed 2, .mixed 2, .mixed 4),[(0, 0, 0, 1), (1, 0, 0, 0)],[]⟩,
    ⟨(.mixed 14, .mixed 4, .mixed 2),[(1, 0, 0, 0)],[.pure (0) (1)]⟩,
    ⟨(.mixed 14, .mixed 6, .mixed 12),[(1, 0, 0, 0), (0, 1, -1, 1)],[]⟩,
    ⟨(.mixed 3, .mixed 6, .mixed 7),[(0, 0, 0, 1), (1, -1, 1, 0)],[]⟩,
    ⟨(.mixed 3, .mixed 7, .mixed 12),[(1, -1, 1, -1)],[.pure (1) (1)]⟩,
    ⟨(.mixed 7, .mixed 6, .mixed 3),[(0, 0, 0, 1), (1, -1, 1, 0)],[]⟩
  ],
  [
    ⟨(.mixed 4, .mixed 3, .mixed 14),[(1, -1, 0, 1)],[]⟩,
    ⟨(.mixed 12, .mixed 3, .mixed 6),[(1, -1, 1, -1)],[.pure (1) (1)]⟩,
    ⟨(.mixed 2, .mixed 7, .mixed 4),[(0, 0, 0, 1)],[.pure (1) (0)]⟩,
    ⟨(.mixed 3, .mixed 12, .mixed 12),[(0, 0, 1, -1), (1, -1, 0, 0)],[]⟩
  ],
  [
    ⟨(.mixed 4, .mixed 6, .mixed 4),[(0, 0, 0, 1), (1, 0, 0, 0)],[]⟩,
    ⟨(.mixed 2, .mixed 12, .mixed 4),[(1, 0, 0, 0)],[.pure (0) (1)]⟩,
    ⟨(.mixed 2, .mixed 14, .mixed 14),[(1, 0, 0, 0), (0, 0, 1, -2)],[]⟩,
    ⟨(.mixed 6, .mixed 2, .mixed 14),[(1, 0, 0, 0)],[.pure (0) (1)]⟩,
    ⟨(.mixed 14, .mixed 14, .mixed 2),[(1, 0, 0, 0), (0, 0, 1, -2)],[]⟩,
    ⟨(.mixed 3, .mixed 3, .mixed 6),[(0, 0, 0, 1), (1, -1, 1, 0)],[]⟩,
    ⟨(.mixed 7, .mixed 4, .mixed 7),[(0, 0, 0, 1), (2, -1, 0, 0)],[]⟩,
    ⟨(.mixed 7, .mixed 3, .mixed 2),[(0, 0, 0, 1)],[.pure (1) (0)]⟩
  ],
  [
    ⟨(.pure (0) (1), .mixed 3, .mixed 12),[(1, -1, 0, 0)],[.pure (0) (1), .pure (3) (1)]⟩,
    ⟨(.mixed 2, .mixed 4, .mixed 3),[(0, 0, 0, 1)],[.pure (1) (0)]⟩,
    ⟨(.mixed 6, .mixed 7, .mixed 14),[(1, -1, 1, -1)],[.pure (1) (1)]⟩,
    ⟨(.mixed 14, .mixed 7, .mixed 6),[(1, -1, 1, -1)],[.pure (1) (1)]⟩
  ],
  [
    ⟨(.mixed 4, .mixed 3, .mixed 3),[(0, 0, 0, 1), (1, -1, 0, 0)],[]⟩,
    ⟨(.mixed 6, .mixed 12, .mixed 14),[(1, 0, 0, 0), (0, 1, -1, 1)],[]⟩,
    ⟨(.mixed 14, .mixed 12, .mixed 6),[(1, 0, 0, 0), (0, 1, -1, 1)],[]⟩,
    ⟨(.mixed 7, .mixed 14, .mixed 7),[(1, 0, -1, 2), (0, 1, -2, 3)],[.pure (1) (1)]⟩,
    ⟨(.pure (1) (1), .mixed 7, .mixed 12),[(1, -1, 1, -1)],[.pure (1) (1)]⟩
  ],
  [
    ⟨(.mixed 2, .mixed 2, .mixed 7),[(0, 0, 0, 1), (1, 0, -1, 0)],[]⟩,
    ⟨(.mixed 2, .mixed 14, .mixed 3),[(0, 0, 1, -2)],[.pure (1) (0), .pure (2) (3)]⟩,
    ⟨(.mixed 2, .mixed 3, .mixed 12),[(0, 0, 1, -1)],[.pure (1) (0), .pure (1) (3)]⟩,
    ⟨(.mixed 6, .mixed 2, .mixed 3),[(0, 0, 0, 1)],[.pure (1) (0)]⟩
  ],
  [
    ⟨(.mixed 4, .mixed 2, .mixed 12),[(1, 0, 0, 0)],[.pure (0) (1)]⟩,
    ⟨(.mixed 12, .mixed 4, .mixed 14),[(1, 0, 0, 0)],[.pure (0) (1)]⟩,
    ⟨(.mixed 12, .mixed 2, .mixed 4),[(1, 0, 0, 0)],[.pure (0) (1)]⟩,
    ⟨(.mixed 2, .mixed 6, .mixed 2),[(0, 0, 0, 1), (1, 0, 0, 0)],[]⟩,
    ⟨(.mixed 2, .mixed 7, .mixed 7),[(0, 0, 0, 1), (1, 0, -1, 0)],[]⟩,
    ⟨(.mixed 6, .mixed 7, .mixed 3),[(0, 0, 0, 1), (1, -1, 1, 0)],[]⟩
  ],
  [
    ⟨(.mixed 4, .mixed 7, .mixed 12),[(2, -1, 0, 0)],[.pure (0) (1), .pure (3) (2)]⟩,
    ⟨(.mixed 12, .mixed 7, .mixed 4),[(2, -1, 0, 0)],[.pure (0) (1), .pure (3) (2)]⟩,
    ⟨(.mixed 2, .mixed 12, .mixed 7),[(1, 0, -1, 1)],[]⟩,
    ⟨(.mixed 6, .mixed 12, .mixed 3),[(1, -1, 1, -1)],[.pure (1) (1)]⟩,
    ⟨(.mixed 14, .mixed 3, .mixed 14),[(1, -1, 0, 1)],[]⟩,
    ⟨(.mixed 3, .mixed 4, .mixed 14),[(1, -1, 0, 1)],[]⟩,
    ⟨(.mixed 3, .mixed 2, .mixed 4),[(0, 0, 0, 1)],[.pure (1) (0)]⟩
  ],
  [
    ⟨(.mixed 4, .mixed 12, .mixed 12),[(1, 0, 0, 0)],[.pure (0) (1)]⟩,
    ⟨(.mixed 12, .mixed 12, .mixed 4),[(1, 0, 0, 0)],[.pure (0) (1)]⟩,
    ⟨(.mixed 12, .mixed 14, .mixed 14),[(1, 0, 0, 0), (0, 1, -1, 1)],[]⟩,
    ⟨(.mixed 2, .mixed 4, .mixed 6),[(0, 0, 0, 1), (1, 0, 0, 0)],[]⟩,
    ⟨(.mixed 6, .mixed 4, .mixed 2),[(0, 0, 0, 1), (1, 0, 0, 0)],[]⟩,
    ⟨(.mixed 6, .mixed 6, .mixed 12),[(1, 0, 0, 0), (0, 1, -1, 1)],[]⟩,
    ⟨(.mixed 3, .mixed 7, .mixed 4),[(0, 0, 0, 1)],[.pure (1) (0)]⟩
  ],
  [
    ⟨(.mixed 12, .mixed 4, .mixed 3),[(1, -1, 0, 0)],[.pure (0) (1), .pure (3) (1)]⟩,
    ⟨(.mixed 3, .mixed 12, .mixed 4),[(1, -1, 0, 0)],[.pure (0) (1), .pure (3) (1)]⟩,
    ⟨(.mixed 3, .mixed 14, .mixed 14),[(1, -1, 0, 1)],[]⟩,
    ⟨(.mixed 7, .mixed 2, .mixed 14),[(1, 0, -1, 2)],[.pure (1) (1), .pure (2) (-1)]⟩
  ],
  [
    ⟨(.mixed 6, .mixed 2, .mixed 6),[(0, 0, 0, 1), (1, 0, 0, 0)],[]⟩,
    ⟨(.mixed 6, .mixed 14, .mixed 2),[(1, 0, 0, 0)],[.pure (0) (1)]⟩,
    ⟨(.mixed 14, .mixed 3, .mixed 3),[(1, -1, 0, 1)],[]⟩,
    ⟨(.mixed 3, .mixed 4, .mixed 3),[(0, 0, 0, 1), (1, -1, 0, 0)],[]⟩,
    ⟨(.mixed 7, .mixed 7, .mixed 14),[(1, 0, -1, 2), (0, 1, -2, 3)],[.pure (1) (1)]⟩
  ],
  [
    ⟨(.pure (0) (1), .mixed 3, .mixed 4),[(1, -1, 0, 0)],[.pure (0) (1), .pure (3) (1)]⟩,
    ⟨(.mixed 12, .mixed 2, .mixed 7),[(1, 0, -1, 1)],[]⟩,
    ⟨(.mixed 12, .mixed 14, .mixed 3),[(1, -1, 1, -1)],[.pure (1) (1)]⟩,
    ⟨(.mixed 12, .mixed 3, .mixed 12),[(0, 0, 1, -1), (1, -1, 0, 0)],[]⟩,
    ⟨(.mixed 6, .mixed 7, .mixed 6),[(0, 0, 0, 1), (1, -1, 1, 0)],[]⟩,
    ⟨(.mixed 7, .mixed 12, .mixed 14),[(1, -1, 1, -1)],[.pure (1) (1)]⟩
  ],
  [
    ⟨(.mixed 12, .mixed 7, .mixed 7),[(1, 0, -1, 1)],[]⟩,
    ⟨(.mixed 6, .mixed 12, .mixed 6),[(1, 0, 0, 0), (0, 1, -1, 1)],[]⟩,
    ⟨(.mixed 14, .mixed 2, .mixed 12),[(1, 0, 0, 0)],[.pure (0) (1)]⟩,
    ⟨(.mixed 3, .mixed 2, .mixed 7),[(0, 0, 0, 1)],[.pure (1) (0)]⟩,
    ⟨(.mixed 3, .mixed 14, .mixed 3),[(1, -1, 0, 1)],[]⟩,
    ⟨(.mixed 3, .mixed 3, .mixed 12),[(0, 0, 1, -1), (1, -1, 0, 0)],[]⟩,
    ⟨(.mixed 7, .mixed 2, .mixed 3),[(0, 0, 0, 1)],[.pure (1) (0)]⟩
  ],
  [
    ⟨(.mixed 12, .mixed 12, .mixed 7),[(1, 0, -1, 1)],[]⟩,
    ⟨(.mixed 2, .mixed 3, .mixed 4),[(0, 0, 0, 1)],[.pure (1) (0)]⟩,
    ⟨(.mixed 14, .mixed 6, .mixed 7),[(1, -1, 1, -1)],[.pure (1) (1)]⟩,
    ⟨(.mixed 14, .mixed 7, .mixed 12),[(1, -1, 1, -1)],[.pure (1) (1)]⟩,
    ⟨(.mixed 3, .mixed 7, .mixed 7),[(0, 0, 0, 1), (1, -1, 1, 0)],[]⟩,
    ⟨(.mixed 7, .mixed 7, .mixed 3),[(0, 0, 0, 1), (1, -1, 1, 0)],[]⟩
  ],
  [
    ⟨(.mixed 4, .mixed 4, .mixed 14),[(1, 0, 0, 0), (0, 1, 0, -1)],[]⟩,
    ⟨(.mixed 4, .mixed 2, .mixed 4),[(0, 0, 0, 1), (1, 0, 0, 0)],[]⟩,
    ⟨(.mixed 14, .mixed 12, .mixed 12),[(1, 0, 0, 0), (0, 1, -1, 1)],[]⟩,
    ⟨(.mixed 3, .mixed 12, .mixed 7),[(1, -1, 1, -1)],[.pure (1) (1)]⟩,
    ⟨(.mixed 7, .mixed 12, .mixed 3),[(1, -1, 1, -1)],[.pure (1) (1)]⟩
  ],
  [
    ⟨(.mixed 4, .mixed 7, .mixed 4),[(0, 0, 0, 1), (2, -1, 0, 0)],[]⟩,
    ⟨(.mixed 6, .mixed 3, .mixed 14),[(1, -1, 1, -1)],[.pure (1) (1)]⟩,
    ⟨(.mixed 7, .mixed 4, .mixed 2),[(0, 0, 0, 1)],[.pure (1) (0)]⟩
  ],
  [
    ⟨(.mixed 4, .mixed 12, .mixed 4),[(1, 0, 0, 0)],[.pure (0) (1)]⟩,
    ⟨(.mixed 4, .mixed 14, .mixed 14),[(1, 0, 0, 0), (0, 1, 0, -1)],[]⟩,
    ⟨(.mixed 12, .mixed 14, .mixed 6),[(1, 0, 0, 0), (0, 1, -1, 1)],[]⟩,
    ⟨(.mixed 6, .mixed 6, .mixed 4),[(0, 0, 0, 1), (1, 0, 0, 0)],[]⟩,
    ⟨(.mixed 7, .mixed 2, .pure (1) (1)),[(1, 0, -1, 2)],[.pure (1) (1), .pure (2) (-1)]⟩,
    ⟨(.pure (1) (1), .mixed 14, .mixed 3),[(1, -1, 1, -1)],[.pure (1) (1)]⟩,
    ⟨(.pure (1) (1), .mixed 3, .mixed 12),[(1, -1, 1, -1)],[.pure (1) (1)]⟩
  ],
  [
    ⟨(.mixed 4, .mixed 4, .mixed 3),[(0, 0, 0, 1), (1, -1, 0, 0)],[]⟩,
    ⟨(.mixed 7, .mixed 14, .mixed 2),[(1, 0, -1, 2)],[.pure (1) (1), .pure (2) (-1)]⟩
  ],
  [
    ⟨(.mixed 2, .mixed 4, .mixed 12),[(1, 0, 0, 0)],[.pure (0) (1)]⟩,
    ⟨(.mixed 2, .mixed 2, .mixed 2),[(0, 0, 0, 1), (1, 0, 0, 0)],[]⟩,
    ⟨(.mixed 2, .mixed 3, .mixed 7),[(0, 0, 0, 1)],[.pure (1) (0)]⟩,
    ⟨(.mixed 6, .mixed 3, .mixed 3),[(0, 0, 0, 1), (1, -1, 1, 0)],[]⟩,
    ⟨(.pure (1) (1), .mixed 12, .mixed 7),[(1, -1, 1, -1)],[.pure (1) (1)]⟩
  ],
  [
    ⟨(.mixed 4, .mixed 2, .mixed 7),[(0, 0, 0, 1)],[.pure (1) (0)]⟩,
    ⟨(.mixed 4, .mixed 14, .mixed 3),[(1, -1, 0, 1)],[]⟩,
    ⟨(.mixed 4, .mixed 3, .mixed 12),[(1, -1, 0, 0)],[.pure (0) (1), .pure (3) (1)]⟩,
    ⟨(.mixed 12, .mixed 3, .mixed 4),[(1, -1, 0, 0)],[.pure (0) (1), .pure (3) (1)]⟩,
    ⟨(.mixed 2, .mixed 7, .mixed 2),[(0, 0, 0, 1), (1, 0, -1, 0)],[]⟩,
    ⟨(.pure (1) (0), .mixed 12, .mixed 3),[(0, 0, 1, -1)],[.pure (1) (0), .pure (1) (3)]⟩
  ],
  [
    ⟨(.mixed 4, .mixed 6, .mixed 2),[(0, 0, 0, 1), (1, 0, 0, 0)],[]⟩,
    ⟨(.mixed 4, .mixed 7, .mixed 7),[(0, 0, 0, 1), (2, -1, 0, 0)],[]⟩,
    ⟨(.mixed 2, .mixed 12, .mixed 2),[(1, 0, 0, 0), (0, 0, 1, -1)],[]⟩,
    ⟨(.mixed 2, .mixed 14, .mixed 12),[(1, 0, 0, 0)],[.pure (0) (1)]⟩,
    ⟨(.mixed 6, .mixed 2, .mixed 12),[(1, 0, 0, 0)],[.pure (0) (1)]⟩,
    ⟨(.mixed 14, .mixed 4, .mixed 14),[(1, 0, 0, 0), (0, 1, 0, -1)],[]⟩,
    ⟨(.mixed 14, .mixed 2, .mixed 4),[(1, 0, 0, 0)],[.pure (0) (1)]⟩,
    ⟨(.mixed 3, .mixed 3, .mixed 4),[(0, 0, 0, 1), (1, -1, 0, 0)],[]⟩
  ],
  [
    ⟨(.mixed 4, .mixed 12, .mixed 7),[(2, -1, 0, 0)],[.pure (0) (1), .pure (3) (2)]⟩,
    ⟨(.mixed 6, .mixed 6, .mixed 7),[(0, 0, 0, 1), (1, -1, 1, 0)],[]⟩,
    ⟨(.mixed 6, .mixed 7, .mixed 12),[(1, -1, 1, -1)],[.pure (1) (1)]⟩,
    ⟨(.mixed 14, .mixed 7, .mixed 4),[(2, -1, 0, 1)],[.pure (1) (-2), .pure (1) (1)]⟩
  ],
  [
    ⟨(.mixed 4, .mixed 4, .mixed 6),[(0, 0, 0, 1), (1, 0, 0, 0)],[]⟩,
    ⟨(.mixed 6, .mixed 12, .mixed 12),[(1, 0, 0, 0), (0, 1, -1, 1)],[]⟩,
    ⟨(.mixed 14, .mixed 12, .mixed 4),[(1, 0, 0, 0)],[.pure (0) (1)]⟩,
    ⟨(.mixed 14, .mixed 14, .mixed 14),[(1, 0, 0, 0), (0, 0, 1, -2)],[]⟩,
    ⟨(.pure (1) (0), .mixed 14, .mixed 2),[(0, 0, 1, -2)],[.pure (1) (0), .pure (2) (3)]⟩,
    ⟨(.mixed 7, .mixed 3, .mixed 14),[(1, -1, 1, -1)],[.pure (1) (1)]⟩
  ],
  [
    ⟨(.mixed 6, .mixed 3, .mixed 6),[(0, 0, 0, 1), (1, -1, 1, 0)],[]⟩,
    ⟨(.mixed 14, .mixed 4, .mixed 3),[(1, -1, 0, 1)],[]⟩
  ],
  [
    ⟨(.mixed 12, .mixed 4, .mixed 12),[(1, 0, 0, 0)],[.pure (0) (1)]⟩,
    ⟨(.mixed 12, .mixed 2, .mixed 2),[(1, 0, 0, 0), (0, 0, 1, -1)],[]⟩,
    ⟨(.mixed 12, .mixed 3, .mixed 7),[(1, -1, 1, -1)],[.pure (1) (1)]⟩
  ],
  [
    ⟨(.mixed 12, .mixed 7, .mixed 2),[(1, 0, -1, 1)],[]⟩,
    ⟨(.mixed 14, .mixed 2, .mixed 7),[(1, 0, -1, 2)],[.pure (1) (1), .pure (2) (-1)]⟩,
    ⟨(.mixed 14, .mixed 14, .mixed 3),[(1, -1, 0, 1)],[]⟩,
    ⟨(.mixed 14, .mixed 3, .mixed 12),[(1, -1, 1, -1)],[.pure (1) (1)]⟩,
    ⟨(.mixed 3, .mixed 4, .mixed 12),[(1, -1, 0, 0)],[.pure (0) (1), .pure (3) (1)]⟩,
    ⟨(.mixed 3, .mixed 2, .mixed 2),[(0, 0, 0, 1)],[.pure (1) (0)]⟩,
    ⟨(.mixed 3, .mixed 3, .mixed 7),[(0, 0, 0, 1), (1, -1, 1, 0)],[]⟩,
    ⟨(.mixed 7, .mixed 3, .mixed 3),[(0, 0, 0, 1), (1, -1, 1, 0)],[]⟩
  ],
  [
    ⟨(.mixed 4, .mixed 14, .pure (0) (1)),[(1, 0, 0, 0)],[.pure (0) (1)]⟩,
    ⟨(.mixed 12, .mixed 12, .mixed 2),[(1, 0, 0, 0), (0, 0, 1, -1)],[]⟩,
    ⟨(.mixed 12, .mixed 14, .mixed 12),[(1, 0, 0, 0), (0, 1, -1, 1)],[]⟩,
    ⟨(.mixed 2, .mixed 4, .mixed 4),[(0, 0, 0, 1), (1, 0, 0, 0)],[]⟩,
    ⟨(.mixed 14, .mixed 7, .mixed 7),[(1, 0, -1, 2), (0, 1, -2, 3)],[.pure (1) (1)]⟩,
    ⟨(.mixed 3, .mixed 7, .mixed 2),[(0, 0, 0, 1)],[.pure (1) (0)]⟩
  ],
  [
    ⟨(.mixed 4, .mixed 3, .mixed 4),[(0, 0, 0, 1), (1, -1, 0, 0)],[]⟩,
    ⟨(.mixed 14, .mixed 4, .pure (1) (1)),[(2, -1, 0, 1)],[.pure (1) (-2), .pure (1) (1)]⟩,
    ⟨(.mixed 14, .mixed 12, .mixed 7),[(1, -1, 1, -1)],[.pure (1) (1)]⟩,
    ⟨(.mixed 3, .mixed 12, .mixed 2),[(0, 0, 1, -1)],[.pure (1) (0), .pure (1) (3)]⟩,
    ⟨(.mixed 3, .mixed 14, .mixed 12),[(1, -1, 1, -1)],[.pure (1) (1)]⟩,
    ⟨(.mixed 7, .mixed 2, .mixed 12),[(1, 0, -1, 1)],[]⟩
  ],
  [
    ⟨(.mixed 2, .mixed 14, .mixed 4),[(1, 0, 0, 0)],[.pure (0) (1)]⟩,
    ⟨(.mixed 6, .mixed 4, .mixed 14),[(1, 0, 0, 0)],[.pure (0) (1)]⟩,
    ⟨(.mixed 6, .mixed 2, .mixed 4),[(0, 0, 0, 1), (1, 0, 0, 0)],[]⟩,
    ⟨(.mixed 7, .mixed 7, .mixed 12),[(1, 0, -1, 1)],[]⟩
  ],
  [
    ⟨(.mixed 6, .mixed 7, .mixed 4),[(0, 0, 0, 1)],[.pure (1) (0)]⟩,
    ⟨(.mixed 7, .mixed 12, .mixed 12),[(1, 0, -1, 1)],[]⟩
  ],
  [
    ⟨(.mixed 6, .mixed 12, .mixed 4),[(1, 0, 0, 0)],[.pure (0) (1)]⟩,
    ⟨(.mixed 6, .mixed 14, .mixed 14),[(1, 0, 0, 0), (0, 1, -1, 1)],[]⟩,
    ⟨(.mixed 7, .mixed 3, .mixed 6),[(0, 0, 0, 1), (1, -1, 1, 0)],[]⟩
  ],
  [
    ⟨(.mixed 2, .mixed 4, .mixed 7),[(0, 0, 0, 1)],[.pure (1) (0)]⟩,
    ⟨(.mixed 2, .mixed 3, .mixed 2),[(0, 0, 0, 1)],[.pure (1) (0)]⟩,
    ⟨(.mixed 6, .mixed 4, .mixed 3),[(0, 0, 0, 1)],[.pure (1) (0)]⟩
  ],
  [
    ⟨(.mixed 4, .mixed 4, .mixed 12),[(1, 0, 0, 0)],[.pure (0) (1)]⟩,
    ⟨(.mixed 4, .mixed 2, .mixed 2),[(0, 0, 0, 1), (1, 0, 0, 0)],[]⟩,
    ⟨(.mixed 4, .mixed 3, .mixed 7),[(0, 0, 0, 1)],[.pure (1) (0)]⟩,
    ⟨(.mixed 12, .mixed 4, .mixed 4),[(1, 0, 0, 0)],[.pure (0) (1)]⟩,
    ⟨(.mixed 12, .mixed 6, .mixed 14),[(1, 0, 0, 0), (0, 1, -1, 1)],[]⟩
  ],
  [
    ⟨(.mixed 4, .mixed 7, .mixed 2),[(0, 0, 0, 1)],[.pure (1) (0)]⟩,
    ⟨(.mixed 2, .mixed 14, .mixed 7),[(1, 0, -1, 2)],[.pure (1) (1), .pure (2) (-1)]⟩,
    ⟨(.mixed 6, .mixed 2, .mixed 7),[(0, 0, 0, 1)],[.pure (1) (0)]⟩,
    ⟨(.mixed 6, .mixed 14, .mixed 3),[(1, -1, 1, -1)],[.pure (1) (1)]⟩,
    ⟨(.mixed 6, .mixed 3, .mixed 12),[(1, -1, 1, -1)],[.pure (1) (1)]⟩,
    ⟨(.mixed 14, .mixed 3, .mixed 4),[(1, -1, 0, 1)],[]⟩,
    ⟨(.mixed 3, .mixed 4, .mixed 4),[(0, 0, 0, 1), (1, -1, 0, 0)],[]⟩
  ],
  [
    ⟨(.mixed 4, .mixed 12, .mixed 2),[(1, 0, 0, 0)],[.pure (0) (1)]⟩,
    ⟨(.mixed 4, .mixed 14, .mixed 12),[(1, 0, 0, 0)],[.pure (0) (1)]⟩,
    ⟨(.mixed 12, .mixed 14, .mixed 4),[(1, 0, 0, 0)],[.pure (0) (1)]⟩,
    ⟨(.mixed 2, .mixed 6, .mixed 6),[(0, 0, 0, 1), (1, 0, 0, 0)],[]⟩,
    ⟨(.mixed 6, .mixed 6, .mixed 2),[(0, 0, 0, 1), (1, 0, 0, 0)],[]⟩,
    ⟨(.mixed 6, .mixed 7, .mixed 7),[(0, 0, 0, 1), (1, -1, 1, 0)],[]⟩
  ],
  [
    ⟨(.mixed 12, .mixed 6, .mixed 3),[(1, -1, 1, -1)],[.pure (1) (1)]⟩,
    ⟨(.mixed 6, .mixed 12, .mixed 7),[(1, -1, 1, -1)],[.pure (1) (1)]⟩,
    ⟨(.mixed 3, .mixed 14, .mixed 4),[(1, -1, 0, 1)],[]⟩,
    ⟨(.mixed 7, .mixed 4, .mixed 14),[(2, -1, 0, 1)],[.pure (1) (-2), .pure (1) (1)]⟩,
    ⟨(.mixed 7, .mixed 2, .mixed 4),[(0, 0, 0, 1)],[.pure (1) (0)]⟩
  ],
  [
    ⟨(.mixed 6, .mixed 4, .mixed 6),[(0, 0, 0, 1), (1, 0, 0, 0)],[]⟩,
    ⟨(.mixed 3, .mixed 6, .mixed 3),[(0, 0, 0, 1), (1, -1, 1, 0)],[]⟩,
    ⟨(.mixed 7, .mixed 7, .mixed 4),[(0, 0, 0, 1), (2, -1, 0, 0)],[]⟩
  ],
  [
    ⟨(.mixed 12, .mixed 4, .mixed 7),[(2, -1, 0, 0)],[.pure (0) (1), .pure (3) (2)]⟩,
    ⟨(.mixed 12, .mixed 3, .mixed 2),[(0, 0, 1, -1)],[.pure (1) (0), .pure (1) (3)]⟩,
    ⟨(.mixed 7, .mixed 12, .mixed 4),[(2, -1, 0, 0)],[.pure (0) (1), .pure (3) (2)]⟩,
    ⟨(.mixed 7, .mixed 14, .mixed 14),[(1, 0, -1, 2), (0, 1, -2, 3)],[.pure (1) (1)]⟩
  ],
  [
    ⟨(.mixed 2, .mixed 2, .mixed 14),[(1, 0, 0, 0), (0, 0, 1, -2)],[]⟩,
    ⟨(.mixed 6, .mixed 14, .mixed 6),[(1, 0, 0, 0), (0, 1, -1, 1)],[]⟩,
    ⟨(.mixed 14, .mixed 4, .mixed 12),[(1, 0, 0, 0)],[.pure (0) (1)]⟩,
    ⟨(.mixed 14, .mixed 2, .mixed 2),[(1, 0, 0, 0), (0, 0, 1, -2)],[]⟩,
    ⟨(.mixed 14, .mixed 3, .mixed 7),[(1, -1, 1, -1)],[.pure (1) (1)]⟩,
    ⟨(.mixed 3, .mixed 4, .mixed 7),[(0, 0, 0, 1)],[.pure (1) (0)]⟩,
    ⟨(.mixed 3, .mixed 3, .mixed 2),[(0, 0, 0, 1)],[.pure (1) (0)]⟩,
    ⟨(.mixed 7, .mixed 4, .mixed 3),[(0, 0, 0, 1)],[.pure (1) (0)]⟩
  ],
  [
    ⟨(.mixed 12, .mixed 14, .mixed 7),[(1, -1, 1, -1)],[.pure (1) (1)]⟩,
    ⟨(.mixed 2, .mixed 7, .mixed 14),[(1, 0, -1, 2)],[.pure (1) (1), .pure (2) (-1)]⟩,
    ⟨(.mixed 14, .mixed 7, .mixed 2),[(1, 0, -1, 2)],[.pure (1) (1), .pure (2) (-1)]⟩
  ],
  [
    ⟨(.mixed 4, .mixed 4, .mixed 4),[(0, 0, 0, 1), (1, 0, 0, 0)],[]⟩,
    ⟨(.mixed 12, .mixed 6, .mixed 6),[(1, 0, 0, 0), (0, 1, -1, 1)],[]⟩,
    ⟨(.mixed 2, .mixed 12, .mixed 14),[(1, 0, 0, 0)],[.pure (0) (1)]⟩,
    ⟨(.mixed 14, .mixed 12, .mixed 2),[(1, 0, 0, 0)],[.pure (0) (1)]⟩,
    ⟨(.mixed 14, .mixed 14, .mixed 12),[(1, 0, 0, 0), (0, 1, -1, 1)],[]⟩,
    ⟨(.mixed 3, .mixed 14, .mixed 7),[(1, -1, 1, -1)],[.pure (1) (1)]⟩,
    ⟨(.mixed 7, .mixed 2, .mixed 7),[(0, 0, 0, 1), (1, 0, -1, 0)],[]⟩,
    ⟨(.mixed 7, .mixed 14, .mixed 3),[(1, -1, 1, -1)],[.pure (1) (1)]⟩,
    ⟨(.mixed 7, .mixed 3, .mixed 12),[(1, -1, 1, -1)],[.pure (1) (1)]⟩
  ],
  [
    ⟨(.mixed 2, .mixed 2, .mixed 3),[(0, 0, 0, 1)],[.pure (1) (0)]⟩,
    ⟨(.mixed 6, .mixed 3, .mixed 4),[(0, 0, 0, 1)],[.pure (1) (0)]⟩,
    ⟨(.pure (1) (0), .mixed 7, .mixed 4),[(0, 0, 0, 1)],[.pure (1) (0)]⟩,
    ⟨(.mixed 3, .mixed 6, .mixed 6),[(0, 0, 0, 1), (1, -1, 1, 0)],[]⟩,
    ⟨(.mixed 7, .mixed 7, .mixed 7),[(0, 0, 0, 1), (1, 0, -1, 0)],[]⟩
  ],
  [
    ⟨(.mixed 4, .mixed 14, .mixed 4),[(1, 0, 0, 0), (0, 1, 0, -1)],[]⟩,
    ⟨(.mixed 2, .mixed 7, .mixed 3),[(0, 0, 0, 1)],[.pure (1) (0)]⟩,
    ⟨(.mixed 7, .mixed 12, .mixed 7),[(1, 0, -1, 1)],[]⟩
  ],
  [
    ⟨(.mixed 2, .mixed 12, .mixed 3),[(0, 0, 1, -1)],[.pure (1) (0), .pure (1) (3)]⟩
  ],
  [
    ⟨(.pure (0) (1), .mixed 14, .mixed 2),[(1, 0, 0, 0)],[.pure (0) (1)]⟩,
    ⟨(.mixed 12, .mixed 2, .mixed 14),[(1, 0, 0, 0)],[.pure (0) (1)]⟩,
    ⟨(.mixed 2, .mixed 4, .mixed 2),[(0, 0, 0, 1), (1, 0, 0, 0)],[]⟩,
    ⟨(.pure (1) (1), .mixed 14, .mixed 7),[(1, 0, -1, 2), (0, 1, -2, 3)],[.pure (1) (1)]⟩
  ],
  [
    ⟨(.mixed 4, .mixed 4, .mixed 7),[(0, 0, 0, 1), (2, -1, 0, 0)],[]⟩,
    ⟨(.mixed 4, .mixed 3, .mixed 2),[(0, 0, 0, 1)],[.pure (1) (0)]⟩,
    ⟨(.mixed 12, .mixed 7, .mixed 14),[(1, -1, 1, -1)],[.pure (1) (1)]⟩,
    ⟨(.pure (1) (0), .mixed 14, .mixed 3),[(0, 0, 1, -2)],[.pure (1) (0), .pure (2) (3)]⟩,
    ⟨(.mixed 3, .mixed 2, .mixed 14),[(0, 0, 1, -2)],[.pure (1) (0), .pure (2) (3)]⟩,
    ⟨(.mixed 7, .mixed 14, .mixed 6),[(1, -1, 1, -1)],[.pure (1) (1)]⟩
  ],
  [
    ⟨(.mixed 12, .mixed 12, .mixed 14),[(1, 0, 0, 0), (0, 1, -1, 1)],[]⟩,
    ⟨(.mixed 2, .mixed 2, .mixed 6),[(0, 0, 0, 1), (1, 0, 0, 0)],[]⟩,
    ⟨(.mixed 2, .mixed 14, .mixed 2),[(1, 0, 0, 0), (0, 0, 1, -2)],[]⟩,
    ⟨(.mixed 6, .mixed 4, .mixed 12),[(1, 0, 0, 0)],[.pure (0) (1)]⟩,
    ⟨(.mixed 6, .mixed 3, .mixed 7),[(0, 0, 0, 1), (1, -1, 1, 0)],[]⟩,
    ⟨(.mixed 14, .mixed 4, .mixed 4),[(1, 0, 0, 0), (0, 1, 0, -1)],[]⟩,
    ⟨(.mixed 3, .mixed 7, .mixed 14),[(1, -1, 1, -1)],[.pure (1) (1)]⟩
  ],
  [
    ⟨(.mixed 4, .mixed 14, .mixed 7),[(2, -1, 0, 1)],[.pure (1) (-2), .pure (1) (1)]⟩,
    ⟨(.mixed 12, .mixed 2, .mixed 3),[(0, 0, 1, -1)],[.pure (1) (0), .pure (1) (3)]⟩,
    ⟨(.mixed 6, .mixed 7, .mixed 2),[(0, 0, 0, 1)],[.pure (1) (0)]⟩,
    ⟨(.mixed 3, .mixed 12, .mixed 14),[(1, -1, 1, -1)],[.pure (1) (1)]⟩
  ],
  [
    ⟨(.mixed 4, .mixed 6, .mixed 6),[(0, 0, 0, 1), (1, 0, 0, 0)],[]⟩,
    ⟨(.mixed 12, .mixed 7, .mixed 3),[(1, -1, 1, -1)],[.pure (1) (1)]⟩,
    ⟨(.mixed 6, .mixed 12, .mixed 2),[(1, 0, 0, 0)],[.pure (0) (1)]⟩,
    ⟨(.mixed 6, .mixed 14, .mixed 12),[(1, 0, 0, 0), (0, 1, -1, 1)],[]⟩,
    ⟨(.mixed 14, .mixed 14, .mixed 4),[(1, 0, 0, 0), (0, 1, 0, -1)],[]⟩,
    ⟨(.mixed 3, .mixed 2, .mixed 3),[(0, 0, 0, 1)],[.pure (1) (0)]⟩,
    ⟨(.mixed 7, .mixed 3, .mixed 4),[(0, 0, 0, 1)],[.pure (1) (0)]⟩
  ],
  [
    ⟨(.mixed 12, .mixed 12, .mixed 3),[(0, 0, 1, -1), (1, -1, 0, 0)],[]⟩,
    ⟨(.mixed 3, .mixed 7, .mixed 3),[(0, 0, 0, 1), (1, -1, 1, 0)],[]⟩
  ],
  [
    ⟨(.mixed 12, .mixed 4, .mixed 2),[(1, 0, 0, 0)],[.pure (0) (1)]⟩,
    ⟨(.mixed 12, .mixed 6, .mixed 12),[(1, 0, 0, 0), (0, 1, -1, 1)],[]⟩,
    ⟨(.mixed 3, .mixed 12, .mixed 3),[(0, 0, 1, -1), (1, -1, 0, 0)],[]⟩,
    ⟨(.pure (1) (1), .mixed 7, .mixed 14),[(1, 0, -1, 2), (0, 1, -2, 3)],[.pure (1) (1)]⟩
  ],
  [
    ⟨(.mixed 2, .mixed 3, .mixed 14),[(0, 0, 1, -2)],[.pure (1) (0), .pure (2) (3)]⟩,
    ⟨(.mixed 14, .mixed 4, .mixed 7),[(2, -1, 0, 1)],[.pure (1) (-2), .pure (1) (1)]⟩,
    ⟨(.mixed 14, .mixed 3, .mixed 2),[(0, 0, 1, -2)],[.pure (1) (0), .pure (2) (3)]⟩,
    ⟨(.mixed 3, .mixed 4, .mixed 2),[(0, 0, 0, 1)],[.pure (1) (0)]⟩,
    ⟨(.mixed 3, .mixed 6, .mixed 12),[(1, -1, 1, -1)],[.pure (1) (1)]⟩
  ],
  [
    ⟨(.mixed 4, .mixed 2, .mixed 14),[(1, 0, 0, 0)],[.pure (0) (1)]⟩,
    ⟨(.mixed 12, .mixed 14, .mixed 2),[(1, 0, 0, 0)],[.pure (0) (1)]⟩,
    ⟨(.mixed 2, .mixed 6, .mixed 4),[(0, 0, 0, 1), (1, 0, 0, 0)],[]⟩
  ],
  [
    ⟨(.mixed 4, .mixed 7, .mixed 14),[(2, -1, 0, 1)],[.pure (1) (-2), .pure (1) (1)]⟩,
    ⟨(.mixed 14, .mixed 14, .mixed 7),[(1, 0, -1, 2), (0, 1, -2, 3)],[.pure (1) (1)]⟩,
    ⟨(.mixed 3, .mixed 14, .mixed 2),[(0, 0, 1, -2)],[.pure (1) (0), .pure (2) (3)]⟩,
    ⟨(.mixed 7, .mixed 4, .mixed 12),[(2, -1, 0, 0)],[.pure (0) (1), .pure (3) (2)]⟩,
    ⟨(.mixed 7, .mixed 2, .mixed 2),[(0, 0, 0, 1), (1, 0, -1, 0)],[]⟩,
    ⟨(.mixed 7, .mixed 3, .mixed 7),[(0, 0, 0, 1), (1, -1, 1, 0)],[]⟩
  ],
  [
    ⟨(.mixed 4, .mixed 12, .mixed 14),[(1, 0, 0, 0)],[.pure (0) (1)]⟩,
    ⟨(.mixed 12, .mixed 12, .mixed 6),[(1, 0, 0, 0), (0, 1, -1, 1)],[]⟩,
    ⟨(.mixed 2, .mixed 3, .mixed 3),[(0, 0, 0, 1)],[.pure (1) (0)]⟩,
    ⟨(.mixed 6, .mixed 6, .mixed 14),[(1, 0, 0, 0), (0, 1, -1, 1)],[]⟩,
    ⟨(.mixed 3, .mixed 7, .mixed 6),[(0, 0, 0, 1), (1, -1, 1, 0)],[]⟩,
    ⟨(.mixed 7, .mixed 7, .mixed 2),[(0, 0, 0, 1), (1, 0, -1, 0)],[]⟩,
    ⟨(.pure (1) (1), .mixed 12, .mixed 3),[(1, -1, 1, -1)],[.pure (1) (1)]⟩
  ],
  [
    ⟨(.pure (0) (1), .mixed 7, .mixed 12),[(2, -1, 0, 0)],[.pure (0) (1), .pure (3) (2)]⟩,
    ⟨(.mixed 4, .mixed 2, .mixed 3),[(0, 0, 0, 1)],[.pure (1) (0)]⟩,
    ⟨(.mixed 3, .mixed 12, .mixed 6),[(1, -1, 1, -1)],[.pure (1) (1)]⟩,
    ⟨(.mixed 7, .mixed 12, .mixed 2),[(1, 0, -1, 1)],[]⟩,
    ⟨(.mixed 7, .mixed 14, .mixed 12),[(1, -1, 1, -1)],[.pure (1) (1)]⟩
  ],
  [
    ⟨(.mixed 4, .mixed 7, .mixed 3),[(0, 0, 0, 1)],[.pure (1) (0)]⟩,
    ⟨(.mixed 2, .mixed 2, .mixed 12),[(1, 0, 0, 0), (0, 0, 1, -1)],[]⟩,
    ⟨(.mixed 6, .mixed 14, .mixed 4),[(1, 0, 0, 0)],[.pure (0) (1)]⟩
  ],
  [
    ⟨(.mixed 4, .mixed 12, .mixed 3),[(1, -1, 0, 0)],[.pure (0) (1), .pure (3) (1)]⟩,
    ⟨(.mixed 12, .mixed 3, .mixed 14),[(1, -1, 1, -1)],[.pure (1) (1)]⟩,
    ⟨(.mixed 2, .mixed 7, .mixed 12),[(1, 0, -1, 1)],[]⟩,
    ⟨(.mixed 6, .mixed 6, .mixed 3),[(0, 0, 0, 1), (1, -1, 1, 0)],[]⟩
  ],
  [
    ⟨(.mixed 4, .mixed 4, .mixed 2),[(0, 0, 0, 1), (1, 0, 0, 0)],[]⟩,
    ⟨(.mixed 2, .mixed 12, .mixed 12),[(1, 0, 0, 0), (0, 0, 1, -1)],[]⟩,
    ⟨(.mixed 14, .mixed 2, .mixed 14),[(1, 0, 0, 0), (0, 0, 1, -2)],[]⟩,
    ⟨(.mixed 3, .mixed 3, .mixed 14),[(1, -1, 0, 1)],[]⟩
  ],
  [
    ⟨(.mixed 2, .mixed 7, .pure (1) (0)),[(0, 0, 0, 1)],[.pure (1) (0)]⟩,
    ⟨(.mixed 6, .mixed 4, .mixed 7),[(0, 0, 0, 1)],[.pure (1) (0)]⟩,
    ⟨(.mixed 6, .mixed 3, .mixed 2),[(0, 0, 0, 1)],[.pure (1) (0)]⟩,
    ⟨(.mixed 14, .mixed 7, .mixed 14),[(1, 0, -1, 2), (0, 1, -2, 3)],[.pure (1) (1)]⟩
  ],
]
end OMA.SemiMagicCubes.WholeSquareArrangementMovingCensus
