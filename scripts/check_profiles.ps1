# Run with PowerShell 7. No libraries beyond the .NET runtime are needed.
# A long is sufficient since all counts are at most 16!.
$ErrorActionPreference = 'Stop'
Add-Type -CompilerOptions '/optimize' -TypeDefinition @"
using System;
using System.IO;
using System.Text;

public static class TailProfileScan {
    const int N = 16, R = 17, W = 125;
    static long[] levels = new long[R*R*W];
    static long[] diff = new long[R*W];
    static int[][] prof = new int[R][];

    // p[r] is the new value threshold after prepending the admissible rank r.
    static void Expand(int m, int f, int d, int k) {
        long[] v = levels;
        v[(m*R + d)*W + k]++;
        int[] p = prof[m];
        if (m == N-2) {
            for (int r=f; r<=m; ++r) {
                int b = p[r], a = b==0 ? 0 : d+1;
                v[((m+1)*R+a)*W + k+r]++;
                // The final extension admits every rank in [b,m+1].
                if (b>0) {
                    int j = (a+1)*W+k+r;
                    diff[j+b]++;
                    diff[j+m+2]--;
                } else {
                    for (int s=0; s<=m+1; ++s) {
                        bool clean = s==m+1 || (s<=r && p[s]==0);
                        v[(N*R+(clean ? 0 : 1))*W+k+r+s]++;
                    }
                }
            }
            return;
        }
        int[] u = prof[m+1];
        for (int r=f; r<=m; ++r) {
            int b = p[r];
            for (int s=b; s<=r; ++s) u[s] = Math.Max(b,p[s]);
            for (int s=r+1; s<=m; ++s) u[s] = Math.Max(r,p[s-1])+1;
            u[m+1] = b;
            Expand(m+1,b,b==0 ? 0 : d+1,k+r);
        }
    }

    public static void Run(string output) {
        for (int m=0; m<R; ++m) prof[m] = new int[R];
        Expand(0,0,0,0);
        for (int d=0; d<=N; ++d) {
            long inc=0;
            for (int k=0;k<W;++k) {
                inc+=diff[d*W+k];
                levels[(N*R+d)*W+k]+=inc;
            }
            if (inc!=0) throw new Exception("Incomplete range");
        }
        long cat=1;
        using (StreamWriter writer = new StreamWriter(output,false,new UTF8Encoding(false))) {
            writer.WriteLine("length,depth,inversions,count");
            for (int m=0; m<=N; ++m) {
                if (m>0) cat=cat*(4*m-2)/(m+1);
                for (int i=0; i<=N; ++i) {
                    long sum=0;
                    for (int k=0;k<W;++k) {
                        int idx=(m*R+i)*W+k;
                        if (i>0) levels[idx]+=levels[idx-W];
                        sum+=levels[idx];
                        if (k>m*(m-1)/2 && levels[idx]!=0) throw new Exception("Excess degree");
                        if (k<=m*(m-1)/2 && i<=Math.Max(0,m-2))
                            writer.WriteLine(m+","+i+","+k+","+levels[idx]);
                    }
                    if (i==0 && sum!=cat) throw new Exception("Catalan count mismatch");
                    if (i==N) Console.WriteLine("n="+m+"  avoiders="+sum);
                }
            }
        }
        int checks=0, comparisons=0, zero=0;
        for (int n=0;n<N;++n)
            for(int i=0;i<=Math.Max(0,n-1);++i) {
                comparisons++;
                for(int k=0;k<=n*(n-1)/2;++k) {
                    int idx=(n*R+i)*W+k;
                    long gap=levels[idx+R*W]-levels[idx];
                    if(gap<0 || (k<=n-2 && gap!=0))
                        throw new Exception("Failure "+n+","+i+","+k);
                    if(gap==0)zero++;
                    checks++;
                }
            }
        Console.WriteLine(comparisons+" adjacent depth comparisons, "+checks+
                          " coefficients, "+zero+" equalities, no violations.");
    }
}
"@
[TailProfileScan]::Run((Join-Path (Split-Path $PSScriptRoot) 'logs/counts.csv'))
