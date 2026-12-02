#[derive(Clone, Debug)]
pub struct AhoCorasick<const SIGMA: usize = 26> {
    next: Vec<[u32; SIGMA]>,
    fail: Vec<u32>,
    bfs_order: Vec<usize>,
    ends: Vec<usize>,
}

impl<const SIGMA: usize> AhoCorasick<SIGMA> {
    pub fn new<P: IntoIterator<Item=usize>>(patterns: impl IntoIterator<Item=P>) -> Self {
        let mut next = vec![[0; SIGMA]];
        let mut ends = vec![];

        for pattern in patterns {
            let mut idx = 0;
            for i in pattern {
                if next[idx][i] == 0 {
                    next[idx][i] = next.len() as u32;
                    next.push([0; SIGMA]);
                }
                idx = next[idx][i] as usize;
            }
            ends.push(idx);
        }

        let mut fail = vec![0; next.len()];
        let mut bfs_order = Vec::with_capacity(next.len());
        bfs_order.push(0);
        for c in 0..SIGMA {
            if next[0][c] != 0 {
                bfs_order.push(next[0][c] as usize);
            }
        }
        let mut idx = 1;
        while let Some(&i) = bfs_order.get(idx) {
            let f = fail[i] as usize;
            for c in 0..SIGMA {
                let j = next[i][c] as usize;
                if j == 0 {
                    next[i][c] = next[f][c];
                } else {
                    fail[j] = next[f][c];
                    bfs_order.push(j);
                }
            }

            idx += 1;
        }

        Self {
            next,
            fail,
            bfs_order,
            ends,
        }
    }

    #[allow(clippy::len_without_is_empty)]
    pub fn len(&self) -> usize {
        self.next.len()
    }

    pub fn next(&self, state: usize, c: usize) -> usize {
        self.next[state][c] as usize
    }

    pub fn fail(&self, state: usize) -> usize {
        self.fail[state] as usize
    }

    /// 0(空文字列)を含む
    pub fn bfs_order(&self) -> &[usize] {
        &self.bfs_order
    }
    
    pub fn ends(&self) -> &[usize] {
        &self.ends
    }
}

impl<P: IntoIterator<Item=usize>, const SIGMA: usize> FromIterator<P> for AhoCorasick<SIGMA> {
    fn from_iter<I: IntoIterator<Item=P>>(iter: I) -> Self {
        Self::new(iter)
    }
}
